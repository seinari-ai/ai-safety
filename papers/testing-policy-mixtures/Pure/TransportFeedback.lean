import Pure.TransportClassifier

/-! Joint law of the two learners. -/
namespace TransportGame.Categorical
open Real Finset Mirror
noncomputable section
variable {X G D : Type} [Fintype X] [Fintype D] [Fintype G]
  (K : G → X → D → ℝ) (y : X → D → ℝ)
  (p : List (Turn X G D) → G → ℝ) (q : List (Turn X G D) → X → ℝ)

private theorem factor (h) (f : G → Cell X D → ℝ) :
    ∑ o, play K y p q h o * f o.2.1 (cell o) =
      ∑ g, p h g * ∑ i, q h i.1 * source (K g) y i * f g i := by
  simp only [play,cell,Fintype.sum_prod_type,source,mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun g _ => sum_congr rfl fun x _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem row_moment (h) (f : Cell X D → ℝ) :
    ∑ o, play K y p q h o * f (cell o) = ∑ i, q h i.1 * blend K y (p h) i * f i := by
  rw [factor K y p q h (fun _ => f)]
  simp only [blend,mul_sum,sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring

omit [Fintype X] in
theorem blend_mem (v : Valid K y) {u : G → ℝ} (hu : u ∈ stdSimplex ℝ G) : channel (blend K y u) := by
  rw [blend_eq K y hu]; exact source_mem y (mixed_mem K y v hu) (fun x => v (x,none))

theorem play_mem (v : Valid K y) (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hq : ∀ h, q h ∈ stdSimplex ℝ X)
    (h) : play K y p q h ∈ stdSimplex ℝ (Turn X G D) := by
  refine ⟨fun o => ?_,?_⟩
  · apply mul_nonneg (mul_nonneg ((hq h).1 _) ((hp h).1 _))
    exact (source_mem y (z := K o.2.1) (fun x => v (x,some _)) (fun x => v (x,none))).1 (cell o)
  have hh := row_moment K y p q h (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh]; simp_rw [mul_comm (q h _)]
  rw [row_avg _ (blend_mem K y v (hp h)) (q h),(hq h).2]

variable [Nonempty X] [Nonempty D]

theorem score_eq {u : Cell X D → ℝ} (hu : u ∈ (rows X D).carrier) (pos : interior u)
    {m : Cell X D → ℝ} (hm : channel m) :
    (∑ i, block u i.1 * m i * (1-errorBit u i)) = 1 - mean u m := by
  simp only [mul_sub,mul_one,sum_sub_distrib,mean]
  congr 1
  · simp_rw [mul_comm (block u _)]
    rw [row_avg _ hm (block u),(block_mem hu.1).2]
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  have h := radius_pos hu pos i
  have e : block u i.1 = Fintype.card D * radius u i := by
    unfold radius; rw [mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := D)).ne')]
  unfold errorBit; rw [e]; field_simp

theorem score_mem {u : Cell X D → ℝ} (hu : u ∈ (rows X D).carrier) (pos : interior u)
    {m : Cell X D → ℝ} (hm : channel m) : 1 - mean u m ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← score_eq hu pos hm]; exact sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg ((block_mem hu.1).1 _) (hm.1 i)) (sub_nonneg.mpr (error_mem hu pos i).2)
  exact sub_le_self _ (mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hu.1.1 i) (hm.1 i)))

theorem col_moment (v : Valid K y) (r : List (Turn X G D) → Cell X D → ℝ)
    (hr : ∀ h, r h ∈ (rows X D).carrier ∧ interior (r h)) (h) (f : G → ℝ) :
    ∑ o, play K y p (fun h => block (r h)) h o * (1-errorBit (r h) (cell o)) * f o.2.1 =
      ∑ g, p h g * (1-mean (r h) (source (K g) y)) * f g := by
  simp only [mul_assoc]
  rw [factor K y p (fun h => block (r h)) h (fun g i => (1-errorBit (r h) i)*f g)]
  refine sum_congr rfl fun g _ => ?_
  rw [← score_eq (hr h).1 (hr h).2 (source_mem y (z := K g) (fun x => v (x,some g)) (fun x => v (x,none)))]
  simp only [sum_mul,mul_assoc]

#print axioms col_moment
#print axioms row_moment
end
end TransportGame.Categorical
