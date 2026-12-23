import Pure.ObjectiveDual

/-! Rectangular uncertainty: each coordinate has independent supplied intervals
and a live interval. The common probability weights are shared across all
coordinates; choices of points inside the supplied intervals are not tied. -/
namespace ObjectiveTransport.Intervals
open Finset
noncomputable section
variable {G X : Type} [Fintype G]

def fits (a b : G → ℝ) (l u : ℝ) (p : G → ℝ) :=
  ∃ k : G → ℝ, (∀ i, k i ∈ Set.Icc (a i) (b i)) ∧ mix k p ∈ Set.Icc l u

private theorem flip (p k : G → ℝ) : mix p k = mix k p := by
  change ∑ i, k i * p i = ∑ i, p i * k i
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem mono {a b p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) (h : a ≤ b) :
    mix a p ≤ mix b p := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

/-- The entire interval between the two extreme weighted sums is attainable. -/
theorem overlap {a b p : G → ℝ} {l u : ℝ} (hab : a ≤ b) (hlu : l ≤ u)
    (hp : p ∈ stdSimplex ℝ G) : fits a b l u p ↔ mix a p ≤ u ∧ l ≤ mix b p := by
  constructor
  · rintro ⟨k,hk,hl,hu⟩
    exact ⟨(mono hp (show a ≤ k from fun i => (hk i).1)).trans hu,
      hl.trans (mono hp (show k ≤ b from fun i => (hk i).2))⟩
  rintro ⟨ha,hb⟩
  let t := max (mix a p) l
  have mem : t ∈ Set.Icc (mix a p) (mix b p) := ⟨le_max_left _ _,max_le (mono hp hab) hb⟩
  have cv := (convex_Icc (𝕜 := ℝ) a b).linear_image (mix p)
  have ea : mix a p ∈ mix p '' Set.Icc a b := ⟨a,⟨le_rfl,hab⟩,flip p a⟩
  have eb : mix b p ∈ mix p '' Set.Icc a b := ⟨b,⟨hab,le_rfl⟩,flip p b⟩
  obtain ⟨k,hk,ek⟩ := cv.ordConnected.out ea eb mem
  refine ⟨k,fun i => ⟨hk.1 i,hk.2 i⟩,?_⟩
  rw [← flip,ek]; exact ⟨le_max_right _ _,max_le ha hlu⟩

/-- At most K signed rows, stronger than K two-sided intervals. The true
orientation tests the lower end of the supplied box against the live upper
end; false tests the other two endpoints. -/
theorem signed_rejection (a b : X → G → ℝ) (l u : X → ℝ) (hab : ∀ x, a x ≤ b x)
    (hlu : ∀ x, l x ≤ u x) :
    (¬ ∃ p ∈ stdSimplex ℝ G, ∀ x, fits (a x) (b x) (l x) (u x) p) ↔
    ∃ I : Finset (X × Bool), I.card ≤ Fintype.card G ∧
      ∀ p ∈ stdSimplex ℝ G, ∃ z ∈ I, if z.2 then u z.1 < mix (a z.1) p else mix (b z.1) p < l z.1 := by
  let C (z : X × Bool) := if z.2 then a z.1 else -b z.1
  let v (z : X × Bool) := if z.2 then u z.1 else -l z.1
  have neg (w p : G → ℝ) : mix (-w) p = -mix w p := by rw [flip,map_neg,flip p]
  have eq (p : G → ℝ) (hp : p ∈ stdSimplex ℝ G) :
      (∀ x, fits (a x) (b x) (l x) (u x) p) ↔ ∀ z, mix (C z) p ≤ v z := by
    simp only [Prod.forall,Bool.forall_bool,C,v,if_true,Bool.false_eq_true,if_false,neg,neg_le_neg_iff]
    exact forall_congr' fun x => (overlap (hab x) (hlu x) hp).trans and_comm
  rw [show (∃ p ∈ stdSimplex ℝ G, ∀ x, fits (a x) (b x) (l x) (u x) p) ↔
    ∃ p ∈ stdSimplex ℝ G, ∀ z, mix (C z) p ≤ v z from exists_congr fun p => and_congr_right (eq p),reject]
  refine exists_congr fun I => and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  rcases z with ⟨x,_|_⟩ <;> simp [C,v,neg]

theorem rejection (a b : X → G → ℝ) (l u : X → ℝ) (hab : ∀ x, a x ≤ b x)
    (hlu : ∀ x, l x ≤ u x) :
    (¬ ∃ p ∈ stdSimplex ℝ G, ∀ x, fits (a x) (b x) (l x) (u x) p) ↔
    ∃ I : Finset X, I.card ≤ Fintype.card G ∧
      ¬ ∃ p ∈ stdSimplex ℝ G, ∀ x ∈ I, fits (a x) (b x) (l x) (u x) p := by
  classical
  constructor
  · intro h
    obtain ⟨I,hi,bad⟩ := (signed_rejection a b l u hab hlu).mp h
    refine ⟨I.image Prod.fst,card_image_le.trans hi,?_⟩
    rintro ⟨p,hp,ok⟩
    obtain ⟨z,hz,ne⟩ := bad p hp
    have good := (overlap (hab z.1) (hlu z.1) hp).mp (ok z.1 (mem_image_of_mem _ hz))
    split at ne
    · exact ne.not_ge good.1
    · exact ne.not_ge good.2
  · rintro ⟨I,_,no⟩ ⟨p,hp,f⟩; exact no ⟨p,hp,fun x _ => f x⟩

/-- Exact profiles are point intervals, with the same sharp certificate size. -/
theorem exact_rejection (K : G → X → ℝ) (y : X → ℝ) :
    ¬ (fiber K y).Nonempty ↔ ∃ I : Finset X, I.card ≤ Fintype.card G ∧
      ¬ ∃ p ∈ stdSimplex ℝ G, ∀ x ∈ I, mix K p x = y x := by
  let C x i := K i x
  have row (p : G → ℝ) (x : X) : fits (C x) (C x) (y x) (y x) p ↔ mix K p x = y x := by
    rw [coordinates]; simp only [fits,Set.Icc_self,Set.mem_singleton_iff,← funext_iff]
    exact ⟨fun ⟨k,hk,h⟩ => by subst k; exact h,fun h => ⟨C x,rfl,h⟩⟩
  have h := rejection C C y y (fun _ => le_rfl) (fun _ => le_rfl)
  simp_rw [row] at h
  simpa only [fiber,Set.Nonempty,Set.mem_ofPred_eq,funext_iff] using h

/-- A complete certificate checked by K strict scalar inequalities. -/
theorem signed_dual (a b : X → G → ℝ) (l u : X → ℝ) (hab : ∀ x, a x ≤ b x)
    (hlu : ∀ x, l x ≤ u x) :
    (¬ ∃ p ∈ stdSimplex ℝ G, ∀ x, fits (a x) (b x) (l x) (u x) p) ↔
    ∃ I : Finset (X × Bool), I.card ≤ Fintype.card G ∧
      certificate (fun z => if z.2 then a z.1 else -b z.1)
        (fun z => if z.2 then u z.1 else -l z.1) I := by
  rw [signed_rejection a b l u hab hlu]
  simp_rw [verify]; push Not
  refine exists_congr fun I => and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  have neg (w : G → ℝ) : mix (-w) p = -mix w p := by rw [flip,map_neg,flip p]
  rcases z with ⟨x,_|_⟩ <;> simp [neg]

#print axioms overlap
#print axioms signed_rejection
#print axioms rejection
#print axioms exact_rejection
#print axioms signed_dual
end
end ObjectiveTransport.Intervals
