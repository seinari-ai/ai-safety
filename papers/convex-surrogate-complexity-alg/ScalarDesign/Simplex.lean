import ScalarDesign.Dimension

/-!
One H-polytope of allowed laws per action, on the entire simplex. Give all
labels their own pure outcome. For each forbidden triple (x,b,z), exclude b
when the mass of {x,z} dominates the mass outside that pair. There is one
further label, with its own private outcome, never a forbidden middle.
-/

open Finset ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Simplex
open Faces

variable {A J U : Type*} [Fintype A]

/-- H is the ratio of protected mass to outside mass. -/
def Allowed (T : J → Triple A) (base : A) (H : ℝ) (p : A → ℝ) (s : ℝ) : Set A :=
  {a | (∀ x, a ≠ x → p x ≤ H * (s - p x)) ∧ (a ≠ base → ∀ j, a = (T j).b →
    p (T j).x + p (T j).z ≤ H * (s - p (T j).x - p (T j).z))}

def Meets (T : J → Triple A) (base : A) (H : ℝ) (L : A → U → ℝ) (f : U → A) :=
  ∀ p : A → ℝ, (∀ x, 0 ≤ p x) → 0 < ∑ x, p x →
    Gap (risk L p) f (Allowed T base H p (∑ x, p x))

variable {T : J → Triple A} {base : A} {H : ℝ}

theorem pure {L : A → U → ℝ} {f : U → A} (h : Meets T base H L f) (a : A) :
    Gap (L a) (fun u => some (f u)) {some a} := by
  let p : A → ℝ := fun i => if i = a then 1 else 0
  have e : (∑ x, p x) = 1 := by simp [p]
  have r : risk L p = L a := by ext; simp [risk,p,ite_mul]
  have ha := h p (by intro i; unfold p; split <;> norm_num) (by rw [e]; norm_num)
  rw [r,e] at ha
  obtain ⟨hb,v,δ,hd,hv⟩ := ha
  refine ⟨hb,v,δ,hd,fun u hu => hv u (fun he => ?_)⟩
  have hn : f u ≠ a := fun hh => hu (by simp [hh])
  have hd' := he.1 a hn
  norm_num [p] at hd'

theorem not_zero [Nonempty J] [Subsingleton U] {L : A → U → ℝ} {f : U → A} :
    ¬ Meets T base H L f := by
  intro h
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨_,u,_⟩ := pure h (T j).x
  have e (a : A) : f u = a := Option.some.inj ((pure h a).best
    (u := u) (fun v => by rw [Subsingleton.elim u v]))
  exact (T j).xz ((e _).symm.trans (e _))

theorem extract {L : A → ℝ → ℝ} {f : ℝ → A} (h0 : ∀ j, (T j).b ≠ base)
    (hc : ConvexLoss L) (h : Meets T base H L f) : ∃ r, Orders T r := by
  choose r hr hs using fun a => mark (pure h a)
  have e (x) : f (r x) = x := Option.some.inj (hr x)
  refine ⟨r,fun x y he => (e x).symm.trans (he ▸ e y),fun j => ?_⟩
  have hn (x : A) (hx : x ≠ (T j).b) : some (f (r (T j).b)) ≠ some x := by simp [e,Ne.symm hx]
  refine same_side (hc _) (hc _) (hs _ _ (hn _ (T j).xb)) (hs _ _ (hn _ (T j).zb)) ?_
  intro u v hu hv hb
  let p : A → ℝ := fun i => (if i = (T j).x then u else 0) + (if i = (T j).z then v else 0)
  have he : (∑ i, p i) = u+v := by simp [p,sum_add_distrib]
  have hrisk : risk L p = mix u v (L (T j).x) (L (T j).z) := by
    ext; simp [risk,p,mix,add_mul,ite_mul,sum_add_distrib]
  have ha := h p (by intro i; unfold p; split_ifs <;> linarith) (by rw [he]; positivity)
  rw [hrisk,he] at ha
  have ht := ha.best hb
  rw [e] at ht
  have hh := ht.2 (h0 j) j rfl
  simp [p,(T j).xz,(T j).xz.symm] at hh
  linarith

/-- An upper bound from any one center. -/
theorem single_upper (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (x : A)
    (g : A → ℝ) (hx : g x = 0) (hb : ∀ a, g a ≤ H) :
    ∑ a, p a * g a ≤ H * ((∑ a, p a) - p x) := by
  have h : ∑ a, p a * g a ≤ ∑ a, (p a * H - if a = x then p x * H else 0) := by
    apply sum_le_sum
    intro a _
    by_cases he : a = x
    · simp [he,hx]
    rw [if_neg he,sub_zero]
    exact mul_le_mul_of_nonneg_left (hb a) (hp a)
  rw [sum_sub_distrib,← sum_mul,sum_ite_eq',if_pos (mem_univ _)] at h
  linarith

theorem pair_upper (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) {x z : A} (hxz : x ≠ z)
    (g : A → ℝ) (hx : g x = 0) (hb : ∀ a, g a ≤ H) :
    ∑ a, p a * g a ≤ p z*g z + H * ((∑ a, p a) - p x - p z) := by
  have h : ∑ a, p a * g a ≤ ∑ a, ((p a * H - if a = x then p x * H else 0) -
      if a = z then p z * (H - g z) else 0) := by
    apply sum_le_sum
    intro a _
    by_cases he : a = x
    · simp [he,hx,hxz]
    rw [if_neg he,sub_zero]
    by_cases hz : a = z
    · rw [if_pos hz,hz]; linarith
    rw [if_neg hz,sub_zero]
    exact mul_le_mul_of_nonneg_left (hb a) (hp a)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,sum_ite_eq',sum_ite_eq',
    if_pos (mem_univ _),if_pos (mem_univ _)] at h
  linarith

theorem pair_lower (p g : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hg : ∀ a, 0 ≤ g a)
    {x z : A} (hxz : x ≠ z) (hz : p z ≤ p x) (hx : 1 ≤ g x) {d : ℝ}
    (he : d + 2 ≤ g x + g z) :
    p z * d + (p x + p z) ≤ ∑ a, p a * g a := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun a => p a * g a)
    (subset_univ ({x,z} : Finset A)) (fun a _ _ => mul_nonneg (hp a) (hg a))
  rw [sum_pair hxz] at h
  linarith [mul_le_mul_of_nonneg_left he (hp z),mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hz)]

/-- A metric code with quantitative detours gives a full-simplex calibration.
The default label is used off the disjoint unit balls. -/
theorem sound [Finite J] (c : Code T U) (base : A)
    (sep : ∀ x y, x ≠ y → 2 ≤ c.D (c.pt x) (c.pt y))
    (diam : ∀ x y, c.D (c.pt x) (c.pt y) ≤ H)
    (det : ∀ j, c.D (c.pt (T j).x) (c.pt (T j).z) + 4 ≤
      c.D (c.pt (T j).x) (c.pt (T j).b) + c.D (c.pt (T j).b) (c.pt (T j).z)) :
    ∃ f, Meets T base H (fun a => c.D (c.pt a)) f := by
  let f := fun u => (c.decode 1 u).getD base
  refine ⟨f,fun p hp _ => ?_⟩
  let L := fun a => c.D (c.pt a)
  let R := risk L p
  let s := ∑ a, p a
  have bd : BddBelow (Set.range R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    exact sum_nonneg (fun a _ => mul_nonneg (hp a) (c.nonneg _ _))
  have one (x) (u) (hu : f u ≠ x) : R (c.pt x) + (p x - H*(s-p x)) ≤ R u := by
    have hm : 1 ≤ L x u := le_of_not_gt fun hn => hu (by
      simp [f,c.near (δ := 1) (by simpa using sep) hn])
    have h1 : R (c.pt x) ≤ H*(s-p x) := single_upper p hp x (fun i => L i (c.pt x))
      (c.self _) (fun i => diam i x)
    have h2 : p x * L x u ≤ R u := single_le_sum (f := fun a => p a * L a u)
      (fun a _ => mul_nonneg (hp a) (c.nonneg _ _)) (mem_univ x)
    linarith [mul_le_mul_of_nonneg_left hm (hp x)]
  have pair (j) (u) (hu : f u = (T j).b) (hb : f u ≠ base) :
      min (R (c.pt (T j).x)) (R (c.pt (T j).z)) +
      (p (T j).x + p (T j).z - H*(s-p (T j).x-p (T j).z)) ≤ R u := by
    have hnear : c.D (c.pt (T j).b) u < 1 := by
      apply c.decoded
      unfold f at hu hb
      cases he : c.decode 1 u with
      | none => simp [he] at hb
      | some a => simp [he] at hu; rw [hu]
    have hdist (x) (hx : x ≠ (T j).b) : 1 ≤ L x u := by
      unfold L
      linarith [sep x _ hx,c.tri (c.pt x) u (c.pt (T j).b),c.flip u (c.pt (T j).b)]
    have he : c.D (c.pt (T j).x) (c.pt (T j).z) + 2 ≤ L (T j).x u + L (T j).z u := by
      unfold L
      linarith [det j,c.tri (c.pt (T j).x) u (c.pt (T j).b),c.tri (c.pt (T j).b) u (c.pt (T j).z),
        c.flip u (c.pt (T j).b),c.flip u (c.pt (T j).z)]
    have side (x z : A) (hxz : x ≠ z) (hz : p z ≤ p x) (hx : x ≠ (T j).b)
        (e : c.D (c.pt x) (c.pt z) + 2 ≤ L x u + L z u) :
        R (c.pt x) + (p x + p z - H*(s-p x-p z)) ≤ R u := by
      have hi : R (c.pt x) ≤ p z*c.D (c.pt z) (c.pt x) + H*(s-p x-p z) :=
        pair_upper p hp hxz (fun i => L i (c.pt x)) (c.self _) (fun i => diam i x)
      rw [c.flip (c.pt z) (c.pt x)] at hi
      have lo : p z*c.D (c.pt x) (c.pt z) + (p x+p z) ≤ R u :=
        pair_lower p (fun i => L i u) hp (fun _ => c.nonneg _ _) hxz hz (hdist x hx) e
      linarith
    rcases le_total (p (T j).z) (p (T j).x) with hz|hz
    · exact le_trans (add_le_add (min_le_left _ _) le_rfl) (side _ _ (T j).xz hz (T j).xb he)
    have hh := side _ _ (T j).xz.symm hz (T j).zb (by rw [c.flip,add_comm (L _ u)]; exact he)
    linarith [min_le_right (R (c.pt (T j).x)) (R (c.pt (T j).z))]
  obtain ⟨d,hd,hδ⟩ := Code.margin (fun x : {a : A // H*(s-p a) < p a} =>
    sub_pos.mpr x.property)
  obtain ⟨e,he,hε⟩ := Code.margin (fun j : {i : J //
      H*(s-p (T i).x-p (T i).z) < p (T i).x + p (T i).z} => sub_pos.mpr j.property)
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun x => R (c.pt x)) ⟨base,mem_univ _⟩
  refine ⟨bd,c.pt a,min d e,lt_min hd he,fun u hu => ?_⟩
  change R (c.pt a) + min d e ≤ R u
  have hn : ¬ ((∀ x, f u ≠ x → p x ≤ H * (s - p x)) ∧ (f u ≠ base → ∀ j, f u = (T j).b →
      p (T j).x + p (T j).z ≤ H * (s - p (T j).x - p (T j).z))) := hu
  by_cases hs : ∀ x, f u ≠ x → p x ≤ H * (s - p x)
  · obtain ⟨hb,hb'⟩ := Classical.not_imp.mp (fun h' => hn ⟨hs,h'⟩)
    obtain ⟨j,hj⟩ := not_forall.mp hb'
    obtain ⟨hj',hh⟩ := Classical.not_imp.mp hj
    have hi := le_min (ha (T j).x (mem_univ _)) (ha (T j).z (mem_univ _))
    exact (add_le_add hi ((min_le_right _ _).trans (hε ⟨j,not_le.mp hh⟩))).trans (pair j u hj' hb)
  obtain ⟨x,hx⟩ := not_forall.mp hs
  obtain ⟨hx',hh⟩ := Classical.not_imp.mp hx
  exact (add_le_add (ha x (mem_univ _)) ((min_le_left _ _).trans (hδ ⟨x,not_le.mp hh⟩))).trans
    (one x u hx')

end ScalarDesign.Simplex
