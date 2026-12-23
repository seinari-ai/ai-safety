import Universal.Menu

/-! # Parallel line segments and supporting slopes
Two segments with proportional displacements and the same truthful choices
must have proportional risk increments. No derivative or continuity assumption.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Universal
open Sites

/-- Equality of chosen support slopes determines a convex function up to translation,
even including both endpoints. -/
theorem sameSlopes (F G d : ℝ → ℝ)
    (hF : ∀ a ∈ UnitSeg, ∀ b ∈ UnitSeg, (b-a)*d a ≤ F b - F a)
    (hG : ∀ a ∈ UnitSeg, ∀ b ∈ UnitSeg, (b-a)*d a ≤ G b - G a) :
    F 1 - F 0 = G 1 - G 0 := by
  let H x := F x - G x
  have bound (n : ℕ) : ∀ a ∈ UnitSeg, ∀ b ∈ UnitSeg, a ≤ b →
      2^n * |H b - H a| ≤ (b-a) * (d b - d a) := by
    induction n with
    | zero =>
      intro a ha b hb _
      rw [pow_zero,one_mul,abs_le]
      unfold H
      constructor <;> linarith only [hF a ha b hb,hF b hb a ha,hG a ha b hb,hG b hb a ha]
    | succ n ih =>
      intro a ha b hb hab
      let m := (a+b)/2
      have am : a ≤ m := by unfold m; linarith
      have mb : m ≤ b := by unfold m; linarith
      have hm : m ∈ UnitSeg := ⟨ha.1.trans am,mb.trans hb.2⟩
      have tri := mul_le_mul_of_nonneg_left (abs_sub_le (H b) (H m) (H a))
        (show 0 ≤ (2:ℝ)^n by positivity)
      have l := ih a ha m hm am
      have u := ih m hm b hb mb
      rw [pow_succ]
      unfold m at tri l u
      linarith only [tri,l,u]
  by_contra ne
  have hp : 0 < |H 1-H 0| := abs_pos.mpr (by unfold H; intro h; apply ne; linarith)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((d 1-d 0)/|H 1-H 0|) (show (1:ℝ) < 2 by norm_num)
  have := bound n 0 zero_seg 1 one_seg zero_le_one
  linarith only [this,(div_lt_iff₀ hp).mp hn]

namespace Nine

/-- Strict comparisons on the portion of the chart used by the obstruction. -/
structure Truth where
  price : Label → Row Space
  strict : ∀ x ∈ box, ∀ y ∈ box, label x ≠ label y → price (label y) x < price (label x) x

namespace Truth

variable (T : Truth)

def value (z : Space) := T.price (label z) z

theorem weak {x y : Space} (hx : x ∈ box) (hy : y ∈ box) : T.price (label y) x ≤ T.value x := by
  rcases eq_or_ne (label x) (label y) with he | ne
  · rw [← he]; exact le_rfl
  · exact (T.strict _ hx _ hy ne).le

theorem support (u : ℝ → Space) (hu : ∀ t ∈ UnitSeg, u t ∈ box) (V : Space)
    (hv : ∀ a b, u b - u a = (b-a) • V) (a : ℝ) (ha : a ∈ UnitSeg) (b : ℝ) (hb : b ∈ UnitSeg) :
    (b-a) * (T.price (label (u a))).linear V ≤ T.value (u b) - T.value (u a) := by
  have he := (T.price (label (u a))).linearMap_vsub (u b) (u a)
  rw [vsub_eq_sub,vsub_eq_sub,hv,map_smul,smul_eq_mul] at he
  rw [he]
  exact sub_le_sub (T.weak (hu _ hb) (hu _ ha)) le_rfl

theorem proportional (u v : ℝ → Space) (hu : ∀ t ∈ UnitSeg, u t ∈ box)
    (hv : ∀ t ∈ UnitSeg, v t ∈ box) (hlabel : ∀ t ∈ UnitSeg, label (v t) = label (u t))
    (V : Space) (K : ℝ) (hk : 0 ≤ K) (h₁ : ∀ a b, u b - u a = (b-a) • V)
    (h₂ : ∀ a b, v b - v a = (b-a) • K • V) :
    T.value (v 1) - T.value (v 0) = K * (T.value (u 1) - T.value (u 0)) := by
  rw [mul_sub]
  apply sameSlopes (fun x => T.value (v x)) (fun x => K*T.value (u x))
    (fun x => K * (T.price (label (u x))).linear V)
  · intro a ha b hb
    have h := T.support v hv (K • V) h₂ a ha b hb
    rwa [hlabel _ ha,map_smul,smul_eq_mul] at h
  · intro a ha b hb
    linarith only [mul_le_mul_of_nonneg_left (T.support u hu V h₁ a ha b hb) hk]

/-- The risk on a ray as the two shape parameters vary. -/
def risk (m : ℕ) (A B x p q : ℝ) := T.value (base (dy m) x p q A B)

def f (m : ℕ) := T.risk m 0 0
def k (m : ℕ) := T.risk m 1 0
def l (m : ℕ) := T.risk m 0 1

private def along (s x p q A B i j k : ℝ) (t : ℝ) := base s (x+t*i) (p+t*j) (q+t*k) A B

private def dir (s i j k : ℝ) : Space := ![i,j+k,(j+k)*s,(j+k)*s^2,j,0,0,0]

private theorem delta (s x p q A B i j k a b : ℝ) :
    along s x p q A B i j k b - along s x p q A B i j k a =
      (b-a) • dir s i ((1+A)*j+B*(j+k)) (k+B*(j+k)) := by
  funext r
  fin_cases r <;> simp [along,dir,base,raw] <;> ring

private theorem scale_dir {s i j k u v K : ℝ} (hi : i = K*i) (hu : u = K*j) (hv : v = K*k) :
    dir s i u v = K • dir s i j k := by
  rw [hu,hv]
  funext r
  fin_cases r <;> simp [dir] <;> first | exact hi | ring

private theorem segment {x i : ℝ} (hx : x ∈ UnitSeg) (hi : x+i ∈ UnitSeg)
    (t : ℝ) (ht : t ∈ UnitSeg) : x+t*i ∈ UnitSeg := by
  simpa [smul_eq_mul] using (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).add_smul_sub_mem hx hi ht

/-- Along an eigen-direction of the displacement matrix a common label transports
all secant increments, including endpoint increments. -/
theorem shift (m : ℕ) {x p q A B : ℝ} (hx : x ∈ UnitSeg) (hp : p ∈ UnitSeg)
    (hq : q ∈ UnitSeg) (ha : A ∈ UnitSeg) (hb : B ∈ UnitSeg) (i j k K : ℝ)
    (hi : x+i ∈ UnitSeg) (hj : p+j ∈ UnitSeg) (hk : q+k ∈ UnitSeg) (hK : 0 ≤ K)
    (he₁ : i = K*i) (he₂ : (1+A)*j+B*(j+k) = K*j) (he₃ : k+B*(j+k) = K*k) :
    T.risk m A B (x+i) (p+j) (q+k) - T.risk m A B x p q =
      K * (T.f m (x+i) (p+j) (q+k) - T.f m x p q) := by
  have mem (a b : ℝ) (ha : a ∈ UnitSeg) (hb : b ∈ UnitSeg) (t : ℝ) (ht : t ∈ UnitSeg) :
      along (dy m) x p q a b i j k t ∈ box := tests_box (base_mem (ray m)
    (segment hx hi t ht) (segment hp hj t ht) (segment hq hk t ht) ha hb)
  have lab (t : ℝ) (ht : t ∈ UnitSeg) := variable_base (ray m)
    (segment hx hi t ht) (segment hp hj t ht) (segment hq hk t ht) ha hb
  have h := T.proportional (along (dy m) x p q 0 0 i j k) (along (dy m) x p q A B i j k)
    (mem 0 0 zero_seg zero_seg) (mem A B ha hb) lab (dir (dy m) i j k) K hK
    (fun a b => by rw [delta]; simp) (fun a b => by rw [delta,scale_dir he₁ he₂ he₃])
  simpa [f,risk,along] using h

end Truth
end Nine
end Universal
