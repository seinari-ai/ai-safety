import Pure.TransportRows

/-! The row player is a classifier of the fair query-source bit. At a fit
all tests have error one half. Far from the hull a fixed randomized test
has error less than (1−d)/2 against every goal, for every d below the gap. -/
namespace TransportGame.Categorical
open Finset Real Mirror ObjectiveTransport
open scoped Classical
noncomputable section
variable {X G D : Type} [Fintype X] [Fintype D] [Fintype G]
  (K : G → X → D → ℝ) (y : X → D → ℝ)

def source (z y : X → D → ℝ) (i : Cell X D) :=
  (if i.2.2 then z i.1 i.2.1 else y i.1 i.2.1)/2

def blend (p : G → ℝ) (i : Cell X D) := ∑ g, p g * source (K g) y i

omit [Fintype X] [Fintype D] in
theorem blend_eq {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) :
    blend K y p = source (fun x a => ∑ g, p g * K g x a) y := by
  funext i; unfold blend source; split <;> simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,hp.2,one_mul]

theorem mean_blend (u : Cell X D → ℝ) (p : G → ℝ) :
    mean u (blend K y p) = ∑ g, p g * mean u (source (K g) y) := by
  simp only [mean,blend,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype G] in
theorem source_mem {z : X → D → ℝ} (hz : ∀ x, z x ∈ stdSimplex ℝ D)
    (hy : ∀ x, y x ∈ stdSimplex ℝ D) : channel (source z y) := by
  constructor
  · intro i; unfold source; split <;> apply div_nonneg _ (by norm_num)
    · exact (hz _).1 _
    · exact (hy _).1 _
  · intro x; simp only [block,source,if_true,Bool.false_eq_true,if_false,sum_add_distrib,
      div_eq_mul_inv,← sum_mul,(hz x).2,(hy x).2]; norm_num

omit [Fintype X] in
theorem mixed_mem (v : Valid K y) {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) (x : X) :
    (fun a => ∑ g, p g * K g x a) ∈ stdSimplex ℝ D := by
  have hg (g) : K g x ∈ stdSimplex ℝ D := v (x,some g)
  refine ⟨fun a => sum_nonneg fun g _ => mul_nonneg (hp.1 g) ((hg g).1 a),?_⟩
  rw [sum_comm]; simp only [← mul_sum,fun g => (hg g).2,mul_one,hp.2]

variable [Nonempty X] [Nonempty D]

theorem matched (v : Valid K y) (fit : Fits K y) :
    ∃ p ∈ stdSimplex ℝ G, ∀ u ∈ (rows X D).carrier, mean u (blend K y p) = 1/2 := by
  obtain ⟨p,hp,e⟩ := fit
  refine ⟨p,hp,fun u hu => ?_⟩
  have d : (Fintype.card D:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := D)).ne'
  rw [blend_eq K y hp]; simp only [e]
  have r (x : X) : (∑ a, (u (x,a,true) * (y x a / 2) + u (x,a,false) * (y x a / 2))) =
      block u x / Fintype.card D / 2 := by
    have h : y x ∈ stdSimplex ℝ D := v (x,none)
    have hb : ∀ a : D, u (x,a,true)+u (x,a,false) = block u x / Fintype.card D := hu.2 x
    simp only [← add_mul,hb]; rw [← mul_sum]; simp only [div_eq_mul_inv,← sum_mul,h.2]; ring
  simp only [mean,Fintype.sum_prod_type,Fintype.sum_bool,source,ite_self,r]; simp only [div_eq_mul_inv,← sum_mul,
    (block_mem hu.1).2]; field_simp

private def classifier (x : X) (f : D → Bool) (i : Cell X D) :=
  if i.1 = x ∧ i.2.2 = f i.2.1 then (Fintype.card D:ℝ)⁻¹ else 0

private theorem classifier_mem (x : X) (f : D → Bool) : classifier x f ∈ (rows X D).carrier := by
  have d : (Fintype.card D:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := D)).ne'
  have b (r : X) (a : D) : classifier x f (r,a,true) + classifier x f (r,a,false) =
      if r = x then (Fintype.card D:ℝ)⁻¹ else 0 := by cases h : f a <;> simp [classifier,h]
  have t (r : X) : block (classifier x f) r = if r = x then 1 else 0 := by
    simp only [block,b,sum_const,card_univ,nsmul_eq_mul]; split <;> simp [d]
  refine ⟨⟨fun i => by unfold classifier; split <;> positivity,?_⟩,fun r a => ?_⟩
  · rw [← block_sum]; simp [t]
  rw [b,t]; split <;> simp

private theorem classify {z : X → D → ℝ} (x : X) (hz : z x ∈ stdSimplex ℝ D)
    (hy : y x ∈ stdSimplex ℝ D) :
    ∃ u ∈ (rows X D).carrier, mean u (source z y) = (1 - tv (z x) (y x))/2 := by
  let f (a) := decide (z x a ≤ y x a)
  refine ⟨classifier x f,classifier_mem x f,?_⟩
  have d : (Fintype.card D:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := D)).ne'
  have e (a : D) : (Fintype.card D:ℝ) * (classifier x f (x,a,true) * source z y (x,a,true) +
      classifier x f (x,a,false) * source z y (x,a,false)) = (z x a + y x a - |z x a-y x a|)/4 := by
    by_cases h : z x a ≤ y x a
    · simp [classifier,source,f,h,abs_of_nonpos (sub_nonpos.mpr h)]; field_simp; ring
    · simp [classifier,source,f,h,abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]; field_simp; ring
  unfold mean; rw [Fintype.sum_prod_type,sum_eq_single x]
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,e]
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_add_distrib,hz.2,hy.2,tv]; ring
  · intro r _ h; simp [classifier,h]
  · simp

/- Mean error is linear in a mixture of tests. -/
omit [Nonempty X] [Nonempty D] in
private theorem combine {J : Type} [Fintype J] (p : J → ℝ) (u : J → Cell X D → ℝ) (m : Cell X D → ℝ) :
    mean (∑ j, p j • u j) m = ∑ j, p j * mean (u j) m := by
  simp only [mean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem separated [Nonempty G] {ε d : ℝ} (v : Valid K y) (far : Far K y ε) (lt : d < ε) :
    ∃ u ∈ (rows X D).carrier, ∀ p ∈ stdSimplex ℝ G, mean u (blend K y p) ≤ (1-d)/2 := by
  let S := ↥(rows X D).carrier
  let F (u : S) (g : G) := -mean u.val (source (K g) y)
  let b := (1-d)/2
  have bad : ¬ ∃ p ∈ stdSimplex ℝ G, ∀ u, mix (F u) p ≤ -b := by
    rintro ⟨p,hp,h⟩
    obtain ⟨x,hx⟩ := far p hp
    obtain ⟨u,hu,e⟩ := classify (z := fun x a => ∑ g, p g * K g x a) y x (mixed_mem K y v hp x) (v (x,none))
    have t : ∑ g, p g * -mean u (source (K g) y) ≤ -b := h ⟨u,hu⟩
    simp only [mul_neg,sum_neg_distrib,← mean_blend,blend_eq K y hp] at t
    unfold b at t; linarith
  obtain ⟨I,_,w,hw,r⟩ := (dual_rejection F (fun _ => -b)).mp bad
  let s := ∑ j, w j
  have hs : 0 < s := by
    by_contra! z
    have zero : ∀ i, w i = 0 := fun i => le_antisymm ((single_le_sum (f := w)
      (fun j _ => hw j) (mem_univ i)).trans z) (hw i)
    obtain ⟨g⟩ := ‹Nonempty G›; simpa [zero] using r g
  let U := fun j : ↥I => j.val.val
  let u := ∑ j, (w j/s) • U j
  have sm : ∑ j, w j / s = 1 := by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ hs.ne'
  refine ⟨u,(rows X D).convex.sum_mem (fun i _ => div_nonneg (hw i) hs.le) sm (fun i _ => i.val.property),?_⟩
  have less (g) : mean u (source (K g) y) ≤ b := by
    unfold u; rw [combine]
    simp only [div_mul_eq_mul_div]; simp only [div_eq_mul_inv,← sum_mul]; rw [← div_eq_mul_inv,div_le_iff₀ hs]
    have a : ∑ j, w j * (-b - -mean (U j) (source (K g) y)) < 0 := r g
    simp only [mul_sub,mul_neg,sum_sub_distrib,← sum_mul,sum_neg_distrib] at a
    unfold s; linarith
  intro p hp; rw [mean_blend]
  exact (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (less i) (hp.1 i))).trans_eq
    (by rw [← sum_mul,hp.2,one_mul])

#print axioms separated
#print axioms matched
end
end TransportGame.Categorical
