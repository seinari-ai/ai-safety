import Pure.TransportJoint
import Pure.TransportViable

/-! Read the physical drift on a single supplier tape. At reverse index j,
dropping j+1 observations recovers the history just before the update.
One bad viable path supplies all exposure vectors at once. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [Fintype G] {M H T : ℕ} {P : G → D → ℝ} {y : D → ℝ}

private theorem drop_viable {p : Clock.History G D → G → ℝ} {w : Clock.Tape D M H} {h : Clock.History G D}
    (e : Clock.Viable M P p H w h) (k : ℕ) : Clock.Viable M P p H w (h.drop k) := by
  induction e generalizing k with
  | nil => simp; exact .nil
  | quiet v z ih => cases k with
    | zero => exact v.quiet z
    | succ k => exact ih k
  | hit v i hi s g ih => cases k with
    | zero => exact v.hit i hi s g
    | succ k => exact ih k

theorem total_before {Ω : Type} (f : List Ω → ℝ) (h : List Ω) :
    total (fun h _ => f h) h = ∑ j ∈ range h.length, f (h.drop (j+1)) := by
  induction h with
  | nil => simp [total]
  | cons o h ih => rw [total,ih,List.length_cons,sum_range_succ']; simp

def matrix (M : ℕ) (P : G → D → ℝ) (a : D) (g : G) := M*P g a

theorem drift_eq (ref : D → Word (M*H+1)) (fb : ℕ → D) (y : D → ℝ) (x : Full D M H)
    {p : Clock.History G D → G → ℝ} (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    {w : Clock.Tape D M H} {h : Clock.History G D} (vh : Clock.Viable M P p H w h) (lh : h.length = H) :
    total (pathDrift ref fb y x) h = ∑ j ∈ range H, d y (matrix M P) (fun a i => w (a,i))
      (fun a => cnt (ref a)) (fun j _ => Clock.exposure p (h.drop (j+1))) j x := by
  unfold pathDrift; rw [total_before,lh]; apply sum_congr rfl; intro j hj
  let t := h.drop (j+1)
  have hl : t.length ≤ H := by simp [t,lh]
  have r : H-t.length = j+1 := by simp only [t,List.length_drop,lh]; have := mem_range.mp hj; omega
  have lev (a : D) : atTime (matrix M P) (Clock.exposure p t) a = Clock.level M P p t a := by
    unfold atTime matrix Clock.level; rw [mul_sum]; apply sum_congr rfl; intros; ring
  have seen (a : D) := Clock.Viable.seen_eq hp hP (drop_viable vh (j+1)) hl a
  change mass x (H-t.length) (minus (M:=M) (H:=H) (aux ref fb x) t) + 1/(M:ℝ)*avg y (plus (M:=M) (H:=H) (aux ref fb x) t) = _
  simp only [d,u,v,plus,minus,gradAt,values,aux,avg,mass,r,Nat.cast_succ,mul_sum,sum_div,← sum_add_distrib]
  apply sum_congr rfl; intro a _; unfold t at lev ⊢; rw [seen,lev,Clock.cursor]; field_simp; ring

variable [inst : DecidableEq D]

theorem reveal_drift (ref : D → Word (M*H+1)) (fb : ℕ → D) (hm : 1 ≤ (M:ℝ)) (hh : 0 < H)
    (hy : y ∈ stdSimplex ℝ D) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    {p : Full D M H → Clock.History G D → G → ℝ} (hp : ∀ x h, p x h ∈ stdSimplex ℝ G)
    (w : Clock.Tape D M H) {z : ℝ} (hz : 1 ≤ z) :
    avg (joint (markedLaw M H y)) (fun x => Clock.reveal M P (p x) H
      (Slots.mark (fun h => budget G M H z ≤ total (pathDrift ref fb y x) h)) H [] w) ≤
      (H:ℝ)/(4*(M:ℝ)^3)+2*exp (-z) := by
  let bad := fun x h => Clock.Viable M P (p x) H w h ∧ h.length = H ∧ budget G M H z ≤ total (pathDrift ref fb y x) h
  have witness (x : Full D M H) : ∃ h, (∃ k, bad x k) → bad x h := by
    by_cases e : ∃ k, bad x k
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    · exact ⟨[],fun l => (e l).elim⟩
  choose hist wh using witness
  let m := fun (j : ℕ) x => Clock.exposure (p x) ((hist x).drop (j+1))
  let score := fun x => ∑ j ∈ range H, d y (matrix M P) (fun a i => w (a,i)) (fun a => cnt (ref a)) m j x
  refine le_trans ?_ (tape_tail hm hh hy (matrix M P) (fun a i => w (a,i)) (fun a => cnt (ref a)) m hz)
  apply avg_le (joint_mem (marked_mem hm hh hy)); intro x
  apply Clock.reveal_le (hp x) hP .nil _ (by unfold Slots.mark; split <;> norm_num)
  intro h v l; simp only [List.length_nil,zero_add] at l
  change Slots.mark _ h ≤ Slots.mark (fun u => ¬admissible u ∨ budget G M H z ≤ score u) x
  unfold Slots.mark; split
  · rename_i big; have a := wh x ⟨h,v,l,big⟩
    have eq : total (pathDrift ref fb y x) (hist x) = score x := drift_eq ref fb y x (hp x) hP a.1 a.2.1
    exact (if_pos (Or.inr (eq ▸ a.2.2 : budget G M H z ≤ score x) : ¬admissible x ∨ budget G M H z ≤ score x)).symm.le
  · split <;> norm_num

theorem physical_drift (ref : D → Word (M*(M*T)+1)) (fb : ℕ → D) (hm : 1 ≤ (M:ℝ)) (ht : 0 < T)
    (hd : (Fintype.card D:ℝ) ≤ M) (hy : y ∈ stdSimplex ℝ D) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    {p : Full D M (M*T) → Clock.History G D → G → ℝ} (hp : ∀ x h, p x h ∈ stdSimplex ℝ G)
    {z : ℝ} (hz : 1 ≤ z) :
    avg (joint (markedLaw M (M*T) y)) (fun x => Clock.physical M P (p x)
      (Slots.mark (fun h => budget G M (M*T) z ≤ total (pathDrift ref fb y x) h)) (M*T) []) ≤
      ((M*T:ℕ):ℝ)/(4*(M:ℝ)^3)+2*exp (-z)+2*(Fintype.card D+1:ℝ)*T/M := by
  cases Subsingleton.elim (fun i j : D => Classical.propDecidable (i=j)) inst
  have hh := Nat.mul_pos (show 0 < M by exact_mod_cast zero_lt_one.trans_le hm) ht
  let f := fun x => Slots.mark (fun h : Clock.History G D => budget G M (M*T) z ≤ total (pathDrift ref fb y x) h)
  have hv (x) (h) : f x h ∈ Set.Icc (0:ℝ) 1 := by unfold f Slots.mark; split <;> norm_num
  refine (avg_le (joint_mem (marked_mem hm hh hy)) (fun x => Clock.simulation M (hp x) hP hm hd (f x) (hv x) T)).trans ?_
  have vp := joint_mem (marked_mem hm hh hy)
  have eq (g : Full D M (M*T) → ℝ) (c : ℝ) : avg (joint (markedLaw M (M*T) y)) (fun x => g x+c) = avg (joint (markedLaw M (M*T) y)) g + c := by
    simp only [avg,mul_add,sum_add_distrib,← sum_mul,vp.2,one_mul]
  rw [eq,Threshold.commute]; apply add_le_add_left
  have vc := joint_mem (Clock.coin_mem (D:=D) (H:=M*T) M hm)
  exact (avg_le vc (fun w => reveal_drift ref fb hm hh hy hP hp w hz)).trans_eq (avg_const vc _)

#print axioms physical_drift
end
end TransportGame.Pool.Reserve
