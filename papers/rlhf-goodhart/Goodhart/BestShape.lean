import Goodhart.Shape
import Mathlib.Analysis.SpecificLimits.Basic

/-! Best-of-N: the interior cumulative probabilities parameterize all full-support laws.
Append a very rare top block to realize one more rank without disturbing earlier signs. -/
noncomputable section
namespace Goodhart.Shape
open Filter Topology Real Finset Set
variable {n k : ℕ} {b : Bool}

structure CDF (n : ℕ) where
  F : Fin n → ℝ
  mono : StrictMono F
  pos : ∀ i, 0 < F i
  lt : ∀ i, F i < 1

def append {α : Type} (u : Fin n → α) (x : α) : Fin (n+1) → α := Fin.snoc u x
@[simp] lemma append_cast {α : Type} (u : Fin n → α) (x : α) (i : Fin n) :
    append u x i.castSucc = u i := Fin.snoc_castSucc _ _ _
@[simp] lemma append_last {α : Type} (u : Fin n → α) (x : α) :
    append u x (Fin.last n) = x := Fin.snoc_last _ _

private lemma append_mono {α : Type} [LinearOrder α] {u : Fin n → α} {x : α}
    (hu : StrictMono u) (hx : ∀ i, u i < x) : StrictMono (append u x) := by
  intro i j
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using fun _ : i.castSucc < Fin.last n => hx i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact fun h => ((Fin.castSucc_lt_last j).not_gt h).elim
    | cast i => simpa using fun h : i < j => hu h

/-- `m` counts draws beyond the first. The maximum lies at or below a cut
iff all m+1 draws do. Subtract consecutive CDF values to get the atom masses. -/
def best (F : Fin n → ℝ) (r : Fin (n+1) → ℝ) (m : ℕ) :=
  ∑ i, r i * (append F 1 i ^ (m+1) - (Fin.cons (α := fun _ => ℝ) 0 F i) ^ (m+1))

theorem summation (F : Fin n → ℝ) (r : Fin (n+1) → ℝ) (m : ℕ) :
    best F r m = r (Fin.last n) - ∑ i, delta r i * F i ^ (m+1) := by
  simp only [best,mul_sub,sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => r i * (Fin.cons (α := fun _ => ℝ) 0 F i) ^ (m+1))]
  simp [delta,sub_mul,sum_sub_distrib]
  ring

def jump (F d : Fin n → ℝ) (m : ℕ) := ∑ i, d i * (1-F i) * F i ^ (m+1)

def increment (F : Fin n → ℝ) (r : Fin (n+1) → ℝ) (m : ℕ) := best F r (m+1) - best F r m

lemma increment_eq (F : Fin n → ℝ) (r : Fin (n+1) → ℝ) : increment F r = jump F (delta r) := by
  funext m
  rw [increment,summation,summation,sub_sub_sub_cancel_left,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [pow_succ _ (m+1)]; ring

/-- Integer draws are a subsequence of the exponential sum with scores log F. -/
theorem bon_transfer (P : CDF n) (r : Fin (n+1) → ℝ) (h : Occurs (increment P.F r) b k) :
    Occurs (delta r) b k := by
  rw [increment_eq] at h
  let s := fun i => log (P.F i)
  let w := fun i => delta r i * (1-P.F i)
  have hs : StrictMono s := fun i _ e => log_lt_log (P.pos i) (P.mono e)
  have hm : StrictMono (fun m : ℕ => ((m+1 : ℕ) : ℝ)) := fun _ _ e => Nat.cast_lt.mpr (Nat.succ_lt_succ e)
  have e (m : ℕ) : poly s w (m+1 : ℕ) = jump P.F (delta r) m := by
    simp only [poly,s,w,exp_nat_mul,exp_log (P.pos _),jump]
  have ho : Occurs (poly s w) b k := h.map hm fun i a hi => by rw [e]; exact hi
  apply (poly_transfer s w hs ho).map (t := id) strictMono_id
  intro i a hi
  unfold w at hi
  rw [mul_comm] at hi
  exact (signed_mul (sub_pos.mpr (P.lt i))).mp hi

private lemma sign_limit {α : Type} {l : Filter α} {f : α → ℝ} {x y : ℝ}
    (h : Tendsto f l (𝓝 y)) (hs : ∀ a, Signed a x → Signed a y) :
    ∀ᶠ t in l, ∀ a, Signed a x → Signed a (f t) := by
  refine eventually_all.mpr fun a => ?_
  by_cases e : Signed a x
  · have hp := hs a e
    cases a
    · exact (h.eventually_lt_const hp).mono fun _ he _ => he
    · exact (h.eventually_const_lt hp).mono fun _ he _ => he
  · exact Eventually.of_forall fun _ h' => (e h').elim

private lemma jump_append (F : Fin n → ℝ) (d : Fin (n+1) → ℝ) (x : ℝ) (m : ℕ) :
    jump (append F x) d m = jump F (fun i => d i.castSucc) m + d (Fin.last n)*(1-x)*x^(m+1) := by
  simp [jump,Fin.sum_univ_castSucc]

private lemma last_sign (P : CDF n) (d : Fin (n+1) → ℝ) {x : ℝ} (hx : 0 < x)
    (h₁ : x < 1) (hu : ∀ i, P.F i < x) :
    ∀ᶠ m in atTop, ∀ a, Signed a (d (Fin.last n)) → Signed a (jump (append P.F x) d m) := by
  let z := fun (i : Fin n) (m : ℕ) => d i.castSucc * (1-P.F i) * (P.F i / x)^(m+1)
  have h (i : Fin n) : Tendsto (z i) atTop (𝓝 0) := by
    have h' := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (P.pos i) hx).le ((div_lt_one hx).mpr (hu i))
    simpa [z,pow_succ,mul_assoc] using ((h'.mul_const (P.F i / x)).const_mul (d i.castSucc * (1-P.F i)))
  have l : Tendsto (fun m => jump (append P.F x) d m / x^(m+1)) atTop
      (𝓝 ((1-x)*d (Fin.last n))) := by
    have e (m : ℕ) : jump (append P.F x) d m / x^(m+1) = (∑ i, z i m) + (1-x)*d (Fin.last n) := by
      rw [jump_append,add_div,mul_div_cancel_right₀ _ (pow_pos hx _).ne',mul_comm (1-x)]
      simp [jump,z,mul_pow,inv_pow,div_eq_mul_inv,sum_mul,mul_assoc]
    simp_rw [e]
    simpa using (tendsto_finsetSum univ fun i _ => h i).add_const ((1-x)*d (Fin.last n))
  apply (sign_limit (x := d (Fin.last n)) l fun _ hs => (signed_mul (sub_pos.mpr h₁)).mpr hs).mono
  intro m h' a ha
  have e := h' a ha
  rw [div_eq_inv_mul] at e
  exact (signed_mul (inv_pos.mpr (pow_pos hx _))).mp e

/-- All nonzero signs can be witnessed in order on one integer draw schedule. -/
theorem realize (d : Fin n → ℝ) : ∃ P : CDF n, ∃ t : Fin n → ℕ, StrictMono t ∧
    ∀ i a, Signed a (d i) → Signed a (jump P.F d (t i)) := by
  induction n with
  | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,
      Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨P,t,ht,hs⟩ := ih (fun i => d i.castSucc)
    have preserve : ∀ᶠ x in 𝓝[<] (1:ℝ), ∀ i : Fin n, ∀ a, Signed a (d i.castSucc) →
        Signed a (jump (append P.F x) d (t i)) := by
      refine eventually_all.mpr fun i => ?_
      apply sign_limit _ (hs i)
      simp_rw [jump_append]
      have l : Continuous (fun x : ℝ => jump P.F (fun j => d j.castSucc) (t i) +
          d (Fin.last n)*(1-x)*x^(t i+1)) := by fun_prop
      simpa using l.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto
    have room : ∀ᶠ x in 𝓝[<] (1:ℝ), ∀ i, P.F i < x :=
      eventually_all.mpr fun i => (lt_mem_nhds (P.lt i) : ∀ᶠ x in 𝓝 (1:ℝ), P.F i < x).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,hx,h₁,hu,hp⟩ := (((lt_mem_nhds (zero_lt_one' ℝ)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).and ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin).and
        (room.and preserve))).exists
    obtain ⟨m,hm,hf⟩ := ((eventually_all.mpr fun i => eventually_gt_atTop (t i)).and
      (last_sign P d hx h₁ hu)).exists
    refine ⟨⟨append P.F x,append_mono P.mono hu,?_,?_⟩,append t m,append_mono ht hm,?_⟩
    · intro i; induction i using Fin.lastCases <;> simp [hx,P.pos]
    · intro i; induction i using Fin.lastCases <;> simp [h₁,P.lt]
    · intro i; induction i using Fin.lastCases with
      | last => simpa using hf
      | cast i => simpa using hp i

theorem bon_sharp (r : Fin (n+1) → ℝ) :
    ∃ P : CDF n, ∀ a m, Occurs (increment P.F r) a m ↔ Occurs (delta r) a m := by
  obtain ⟨P,t,ht,hs⟩ := realize (delta r)
  exact ⟨P,fun _ _ => ⟨bon_transfer P r,fun h => by rw [increment_eq]; exact h.map ht hs⟩⟩

end Goodhart.Shape
