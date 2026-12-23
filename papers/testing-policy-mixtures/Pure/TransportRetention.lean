import Pure.TransportOneHot

/-! First h successful labels on a bounded tape. Conditional on having
sufficient hits, the retained labels have the exact normalized product law. -/
namespace TransportGame.Pool.Tape
open Finset Real
open scoped Classical
noncomputable section

def retain (p : ℝ) : ℕ → ℕ → ℝ
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,h+1 => (1-p)*retain p n (h+1) + p*retain p n h

theorem retain_mem {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n h : ℕ) :
    retain p n h ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing h with
  | zero => cases h <;> simp [retain]
  | succ n ih =>
    cases h with
    | zero => simp [retain]
    | succ h =>
      rw [retain]; have l := sub_nonneg.mpr hp.2
      exact ⟨add_nonneg (mul_nonneg l (ih _).1) (mul_nonneg hp.1 (ih _).1),by
        linarith [mul_le_mul_of_nonneg_left (ih (h+1)).2 l,mul_le_mul_of_nonneg_left (ih h).2 hp.1]⟩

theorem retention_tail {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n h : ℕ) :
    1-retain p n h ≤ 2^h * (1-p/2)^n := by
  have z : 0 ≤ 1-p/2 := by linarith [hp.2]
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => norm_num [retain]
    | succ h => simpa [retain] using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h+1))
  | succ n ih =>
    cases h with
    | zero => rw [retain,sub_self]; positivity
    | succ h =>
      have a := mul_le_mul_of_nonneg_left (ih (h+1)) (sub_nonneg.mpr hp.2)
      have b := mul_le_mul_of_nonneg_left (ih h) hp.1
      rw [retain,pow_succ (2:ℝ),pow_succ (1-p/2)]; rw [pow_succ (2:ℝ)] at a
      linarith only [a,b]

theorem enough {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : 1/32 ≤ p) {n h : ℕ} (size : 512*h ≤ n) :
    63/64 ≤ retain p n h := by
  by_cases a : h = 0
  · subst h; norm_num [retain]
  have small : 2 * (63/64:ℝ)^512 ≤ 1/64 := by
    have e : (63/64:ℝ)^64 ≤ 1/2 := by norm_num
    rw [show 512 = 64*8 by norm_num,pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 8) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  have b : (1-p/2)^n ≤ (63/64:ℝ)^(512*h) := (pow_le_pow_left₀ (by linarith [hp.2])
    (by linarith : 1-p/2 ≤ 63/64) n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) size)
  have r := (retention_tail hp n h).trans (mul_le_mul_of_nonneg_left b (by positivity))
  rw [pow_mul,← mul_pow] at r
  have q := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2*(63/64:ℝ)^512) (small.trans (by norm_num))
    (show 1 ≤ h by omega)
  rw [pow_one] at q; linarith only [r.trans (q.trans small)]

variable {I : Type} [Fintype I] [DecidableEq I]

def success (w : I → Bool → ℝ) (n h : ℕ) := retain (chance w) n h

def take : (n h : ℕ) → ((Fin h → I × Bool) → ℝ) → (Fin n → I → Option Bool) → ℝ
  | _,0,f,_ => f Fin.elim0
  | 0,_+1,_,_ => 0
  | n+1,h+1,f,u => match keep (u 0) with
    | none => take n (h+1) f (fun i => u i.succ)
    | some a => take n h (fun z => f (Fin.cons a z)) (fun i => u i.succ)

theorem take_mem (n h : ℕ) (f : (Fin h → I × Bool) → ℝ) (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1)
    (u : Fin n → I → Option Bool) : take n h f u ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing h with
  | zero => cases h <;> simp [take,hf]
  | succ n ih =>
    cases h with
    | zero => exact hf _
    | succ h => rw [take]; split; exact ih _ _ hf _; exact ih _ _ (fun _ => hf _) _

theorem take_law {w : I → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b) (ht : 0 < total w)
    (n h : ℕ) (f : (Fin h → I × Bool) → ℝ) :
    avg (iid (law w) n) (take n h f) = success w n h * avg (iid (norm w) h) f := by
  have wl : law w ∈ stdSimplex ℝ (I → Option Bool) := joint_mem fun i => flag_mem (hw i)
  have z (n : ℕ) (g : (Fin 0 → I × Bool) → ℝ) :
      avg (iid (law w) n) (take n 0 g) = success w n 0 * avg (iid (norm w) 0) g := by
    have eq : g = fun _ => g Fin.elim0 := by funext a; exact congrArg g (Subsingleton.elim _ _)
    rw [show take n 0 g = fun _ => g Fin.elim0 by funext; rw [take],avg_const (w := iid _ _) (joint_mem fun _ => wl)]
    conv_rhs => rhs; rw [eq,avg_const (w := iid _ _) (joint_mem fun _ => norm_mem hw ht)]
    simp [success,retain]
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => exact z _ _
    | succ h => simp [avg,take,success,retain]
  | succ n ih =>
    cases h with
    | zero => exact z _ _
    | succ h =>
      let G := fun a : Option (I × Bool) => match a with
        | none => avg (iid (law w) n) (take n (h+1) f)
        | some x => avg (iid (law w) n) (take n h (fun z => f (Fin.cons x z)))
      have eq (u : I → Option Bool) : avg (iid (law w) n) (fun z => take (n+1) (h+1) f (Fin.cons u z)) = G (keep u) := by
        unfold G; cases e : keep u <;> simp [take,Fin.cons_zero,Fin.cons_succ,e]
      rw [iid_cons]; simp_rw [eq]; rw [one_slot hw ht G]
      simp only [G,ih,avg_scale]; rw [iid_cons (norm w) f]; unfold success; rw [retain]; ring

#print axioms enough
#print axioms take_law
end
end TransportGame.Pool.Tape
