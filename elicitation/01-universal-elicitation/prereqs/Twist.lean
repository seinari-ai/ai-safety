import Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Continuous

/-!
# The twisted flats of Frongillo and Kash, COLT 2015, §5.3, Example 1

For `T = ℝ³` their property is `(x,y,z) ↦ (x + f(z)y, z)`. Their impossibility
argument assumes a twice differentiable score. We work with arbitrary families
of affine scores on types and arbitrary `f`. The local obstruction uses a bounded
box of fibers and three offsets in each fiber. `Simplex` applies it to four outcomes.
-/

noncomputable section
open Set

namespace Elicitation.Twist

/-- All affine scores in the type `(x,y,z)`, indexed by the two report coordinates.
Here higher scores are better. There is no regularity requirement on the four coefficients. -/
structure Scores where
  A : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  C : ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ

def Scores.eval (s : Scores) (a z x y w : ℝ) : ℝ :=
  s.A a z * x + s.B a z * y + s.C a z * w + s.D a z

/-- The published type-space question with unique maximization. -/
def AffineElicitable (f : ℝ → ℝ) : Prop :=
  ∃ s : Scores, ∀ x y z b w : ℝ, (x + f z * y, z) ≠ (b, w) →
    s.eval b w x y z < s.eval (x + f z * y) z x y z

def band : Set ℝ := Icc (-1) 1

private theorem mid : (0 : ℝ) ∈ band := ⟨by norm_num, by norm_num⟩
private theorem lo : (-1 : ℝ) ∈ band := ⟨le_rfl, by norm_num⟩
private theorem hi : (1 : ℝ) ∈ band := ⟨by norm_num, le_rfl⟩

/-- Double the left hand side at each bisection, while the right hand side telescopes.
The argument does not assume continuity or differentiability of either function. -/
private theorem freeze (g h : ℝ → ℝ) {l u : ℝ} {X : Set ℝ} (hlu : l ≤ u)
    (hl : l ∈ X) (hu : u ∈ X) (half : ∀ x ∈ X, ∀ y ∈ X, (x+y)/2 ∈ X)
    (step : ∀ x ∈ X, ∀ y ∈ X, x ≤ y →
      |g y - g x| ≤ (y-x) * (h y - h x)) : g u = g l := by
  have bound (n : ℕ) : ∀ x ∈ X, ∀ y ∈ X, x ≤ y →
      2^n * |g y - g x| ≤ (y-x) * (h y - h x) := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      intro x hx y hy hxy
      let m := (x + y) / 2
      have hxm : x ≤ m := by unfold m; linarith
      have hmy : m ≤ y := by unfold m; linarith
      have hm : m ∈ X := half _ hx _ hy
      have htri := mul_le_mul_of_nonneg_left (abs_sub_le (g y) (g m) (g x))
        (show 0 ≤ (2 : ℝ)^n by positivity)
      have h₁ := ih x hx m hm hxm
      have h₂ := ih m hm y hy hmy
      rw [pow_succ]
      unfold m at *
      linarith only [htri, h₁, h₂]
  by_contra ne
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((u-l) * (h u - h l)) / |g u - g l|)
    (show (1 : ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ hp).mp hn).not_ge (bound n _ hl _ hu hlu)

private theorem half_Icc {l u : ℝ} (x : ℝ) (hx : x ∈ Icc l u) (y : ℝ) (hy : y ∈ Icc l u) :
    (x+y)/2 ∈ Icc l u := by
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

namespace Scores
variable (s : Scores) (f : ℝ → ℝ) (Z : Set ℝ)

/-- Weak truthfulness on the fibers `(a − f(z)y, y, z)`. -/
def SupportsOn (X : Set ℝ) : Prop :=
  ∀ a ∈ X, ∀ z ∈ Z, ∀ b ∈ X, ∀ w ∈ Z, ∀ y ∈ X,
    s.eval b w (a - f z * y) y z ≤ s.eval a z (a - f z * y) y z

abbrev Supports := s.SupportsOn f Z band

/-- The two designated comparisons use the central offset `y=0`. -/
def Splits : Prop :=
  ∀ z ∈ Z, s.eval 0 z (-1) 0 z < s.eval (-1) z (-1) 0 z ∧
            s.eval 0 z 1 0 z < s.eval 1 z 1 0 z

private def G (a z : ℝ) := s.eval a z a 0 z
private def T (a z : ℝ) := s.B a z - s.A a z * f z

variable {s f Z} {X : Set ℝ}

/-- The two extreme offsets in a single fiber control the change in its score slope. -/
private theorem bound (hs : s.SupportsOn f Z X) (hl : -1 ∈ X) (hm : 0 ∈ X) (hu : 1 ∈ X)
    {a b z w : ℝ} (ha : a ∈ X) (hz : z ∈ Z) (hb : b ∈ X) (hw : w ∈ Z) :
    |s.T f b w - s.T f a z + s.A b w * (f w - f z)| ≤
      (b-a) * (s.A b w - s.A a z) + (w-z) * (s.C b w - s.C a z) := by
  have h₁ := hs a ha z hz b hb w hw (-1) hl
  have h₂ := hs a ha z hz b hb w hw 1 hu
  have h₃ := hs b hb w hw a ha z hz 0 hm
  unfold T
  unfold eval at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃]

private theorem tilt_eq (hs : s.SupportsOn f Z X) (hl : -1 ∈ X) (hm : 0 ∈ X) (hu : 1 ∈ X)
    (half : ∀ x ∈ X, ∀ y ∈ X, (x+y)/2 ∈ X) {z : ℝ} (hz : z ∈ Z) :
    s.T f 1 z = s.T f (-1) z := by
  apply freeze (fun a => s.T f a z) (fun a => s.A a z) hi.1 hl hu half
  intro a ha b hb _
  simpa using bound hs hl hm hu ha hz hb hz

private theorem supports_G (hs : s.SupportsOn f Z X) (hm : 0 ∈ X) {a b z w : ℝ}
    (ha : a ∈ X) (hz : z ∈ Z) (hb : b ∈ X) (hw : w ∈ Z) :
    s.G b w + s.A b w * (a-b) + s.C b w * (z-w) ≤ s.G a z := by
  have aux := hs a ha z hz b hb w hw 0 hm
  unfold G eval
  unfold eval at aux
  linarith only [aux]

private theorem convex_G (hs : s.Supports f Z) (hZ : Convex ℝ Z) {x : ℝ} (hx : x ∈ band) :
    ConvexOn ℝ Z (s.G x) := by
  refine ⟨hZ, ?_⟩
  intro z hz w hw a b ha hb hab
  let v := a • z + b • w
  have hv : v ∈ Z := hZ hz hw ha hb hab
  have p := mul_le_mul_of_nonneg_left (supports_G hs mid hx hz hx hv) ha
  have q := mul_le_mul_of_nonneg_left (supports_G hs mid hx hw hx hv) hb
  change s.G x v ≤ a * s.G x z + b * s.G x w
  have he : a * z + b * w = v := rfl
  linarith only [p, q, congrArg (fun t => t * s.G x v) hab,
    congrArg (fun t => t * (s.C x v * v)) hab, congrArg (fun t => t * s.C x v) he]

private def gap (s : Scores) (z : ℝ) := s.G 1 z + s.G (-1) z - 2 * s.G 0 z

private theorem gap_pos (hs : s.Splits Z) {z : ℝ} (hz : z ∈ Z) : 0 < s.gap z := by
  obtain ⟨h₁, h₂⟩ := hs z hz
  unfold gap G eval
  unfold eval at h₁ h₂
  linarith only [h₁, h₂]

private theorem gap_le (hs : s.SupportsOn f Z X) (hl : -1 ∈ X) (hm : 0 ∈ X) (hu : 1 ∈ X)
    {z : ℝ} (hz : z ∈ Z) : s.gap z ≤ s.A 1 z - s.A (-1) z := by
  unfold gap
  linarith only [supports_G hs hm hm hz hu hz, supports_G hs hm hm hz hl hz]

private theorem vertical (hs : s.SupportsOn f Z X) (hl : -1 ∈ X) (hm : 0 ∈ X) (hu : 1 ∈ X)
    (half : ∀ x ∈ X, ∀ y ∈ X, (x+y)/2 ∈ X) {z w : ℝ} (hz : z ∈ Z) (hw : w ∈ Z) :
    |(s.A 1 w - s.A (-1) w) * (f w - f z)| ≤
      (w-z) * ((s.C 1 w + s.C (-1) w) - (s.C 1 z + s.C (-1) z)) := by
  have p := bound hs hl hm hu hu hz hu hw
  have q := bound hs hl hm hu hl hz hl hw
  rw [tilt_eq hs hl hm hu half hw, tilt_eq hs hl hm hu half hz] at p
  rw [abs_le] at p q ⊢
  constructor <;> linarith only [p.1, p.2, q.1, q.2]

/-- If the horizontal score separation is uniformly positive, the twist is frozen. -/
private theorem freeze_twist (hs : s.SupportsOn f Z X) (hl : -1 ∈ X) (hm : 0 ∈ X) (hu : 1 ∈ X)
    (half : ∀ x ∈ X, ∀ y ∈ X, (x+y)/2 ∈ X) {l u d : ℝ} {W : Set ℝ} (hlu : l ≤ u)
    (h₁ : l ∈ W) (h₂ : u ∈ W) (hw : ∀ x ∈ W, ∀ y ∈ W, (x+y)/2 ∈ W)
    (hZ : W ⊆ Z) (hd : 0 < d) (hg : ∀ z ∈ W, d ≤ s.gap z) : f u = f l := by
  have eq : d * f u = d * f l := by
    apply freeze (fun z => d * f z) (fun z => s.C 1 z + s.C (-1) z) hlu h₁ h₂ hw
    intro z hz w hw _
    have hw' := (hg w hw).trans (gap_le hs hl hm hu (hZ hw))
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    apply (mul_le_mul_of_nonneg_right hw' (abs_nonneg (f w - f z))).trans
    rw [← abs_of_pos (hd.trans_le hw'), ← abs_mul]
    exact vertical hs hl hm hu half (hZ hz) (hZ hw)
  exact mul_left_cancel₀ hd.ne' eq

/-- **Rigidity of the twisted flats.** On an open interval of heights, weak
truthfulness plus the two central comparisons forces `f` to be constant. -/
theorem rigid {l u : ℝ} (hs : s.Supports f (Ioo l u)) (ht : s.Splits (Ioo l u))
    {z w : ℝ} (hz : z ∈ Ioo l u) (hw : w ∈ Ioo l u) : f z = f w := by
  have cont (a : ℝ) (ha : a ∈ band) := (convex_G hs (convex_Ioo _ _) ha).continuousOn isOpen_Ioo
  have cg : ContinuousOn s.gap (Ioo l u) :=
    ((cont _ hi).add (cont _ lo)).sub ((cont _ mid).const_mul 2)
  suffices ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≤ y → f y = f x by
    rcases le_total z w with h | h
    · exact (this z hz w hw h).symm
    · exact this w hw z hz h
  intro x hx y hy hxy
  have sub : Icc x y ⊆ Ioo l u := Icc_subset_Ioo hx.1 hy.2
  obtain ⟨v, hv, hv'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy) (cg.mono sub)
  exact freeze_twist hs lo mid hi half_Icc hxy (left_mem_Icc.mpr hxy)
    (right_mem_Icc.mpr hxy) half_Icc sub (gap_pos ht (sub hv)) (fun _ ht' => hv' ht')

/-- On any midpoint-closed grid containing `−1,0,1`, the identity twist forces
one specified tie under *every* weakly truthful score. The grid may be countable. -/
theorem forced_tie (hs : s.SupportsOn id X X) (hl : -1 ∈ X) (hm : 0 ∈ X) (hu : 1 ∈ X)
    (half : ∀ x ∈ X, ∀ y ∈ X, (x+y)/2 ∈ X) :
    s.eval 1 0 1 0 0 ≤ s.eval 0 0 1 0 0 := by
  by_contra! h
  have hg : 0 < s.gap 0 := by
    have aux := hs (-1) hl 0 hm 0 hm 0 hm 0 hm
    unfold gap G eval
    simp only [eval, id_eq] at h aux
    linarith only [h, aux]
  let k := s.C 1 0 + s.C (-1) 0 - 2 * (s.G 0 1 - s.G 0 0)
  have lower (z : ℝ) (hz : z ∈ X) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
      s.gap 0 + k * z ≤ s.gap z := by
    have p := mul_le_mul_of_nonneg_left (supports_G hs hm hm hm hm hz) (sub_nonneg.mpr hz₁)
    have q := mul_le_mul_of_nonneg_left (supports_G hs hm hm hu hm hz) hz₀
    unfold gap k
    linarith only [p, q, supports_G hs hm hu hz hu hm, supports_G hs hm hl hz hl hm]
  have small : ∃ u ∈ X, 0 < u ∧ u ≤ 1 ∧ |k| * u < s.gap 0 / 2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|k| / (s.gap 0 / 2))
      (show (1 : ℝ) < 2 by norm_num)
    have hp (i : ℕ) : (1/2 : ℝ)^i ∈ X := by
      induction i with
      | zero => simpa using hu
      | succ i ih => simpa only [pow_succ, add_zero, mul_one_div] using half _ ih _ hm
    refine ⟨_, hp n, by positivity, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hn
  obtain ⟨u, hu', hp, hle, hsmall⟩ := small
  let W := X ∩ Icc 0 u
  have hw : ∀ x ∈ W, ∀ y ∈ W, (x+y)/2 ∈ W :=
    fun x hx y hy => ⟨half _ hx.1 _ hy.1, half_Icc _ hx.2 _ hy.2⟩
  have g (z : ℝ) (hz : z ∈ W) : s.gap 0 / 2 ≤ s.gap z := by
    have t := (mul_le_mul_of_nonneg_left hz.2.2 (abs_nonneg k)).trans hsmall.le
    linarith only [t, mul_le_mul_of_nonneg_right (neg_le_abs k) hz.2.1,
      lower z hz.1 hz.2.1 (hz.2.2.trans hle)]
  exact hp.ne' (freeze_twist (W := W) (d := s.gap 0 / 2) hs hl hm hu half hp.le
    ⟨hm, le_rfl, hp.le⟩ ⟨hu', hp.le, le_rfl⟩ hw inter_subset_left (by positivity) g)

end Scores

/-- Frongillo–Kash §5.3 Example 1, with neither a regularity hypothesis on the score
nor a regularity hypothesis on the twist. -/
theorem affine_twist_iff (f : ℝ → ℝ) : AffineElicitable f ↔ ∀ z, f z = f 0 := by
  constructor
  · rintro ⟨s, hs⟩ z
    let l := min z 0 - 1
    let u := max z 0 + 1
    have hz : z ∈ Ioo l u := by
      unfold l u
      constructor <;> linarith [min_le_left z 0, le_max_left z 0]
    have ho : (0 : ℝ) ∈ Ioo l u := by
      unfold l u
      constructor <;> linarith [min_le_right z 0, le_max_right z 0]
    apply Scores.rigid (s := s) _ _ hz ho
    · intro a _ v _ b _ w _ y _
      by_cases h : (a, v) = (b, w)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact le_rfl
      · have eq : a - f v * y + f v * y = a := sub_add_cancel _ _
        have h' := hs (a - f v * y) y v b w (by rwa [eq])
        rw [eq] at h'
        exact h'.le
    · intro v _
      constructor
      · simpa using hs (-1) 0 v 0 v (by simp)
      · simpa using hs 1 0 v 0 v (by simp)
  · intro hf
    refine ⟨⟨fun a _ => 2 * a, fun a _ => 2 * a * f 0, fun _ z => 2 * z,
      fun a z => -(a^2 + z^2)⟩, ?_⟩
    intro x y z b w ne
    rw [hf z] at ne ⊢
    simp only [Scores.eval]
    by_cases h : x + f 0 * y = b
    · have nz : z ≠ w := fun he => ne (by rw [h, he])
      linarith only [sq_nonneg (x + f 0 * y - b), sq_pos_of_ne_zero (sub_ne_zero.mpr nz)]
    · linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (z-w)]

end Elicitation.Twist
