import SAE.Model

/-! ℓ¹ contrast. A hard hierarchy with two observed rays gives global
absorption at every positive joint mass. Here the decoder is normalized and
the estimator uses a shared affine ReLU, not an oracle for the codes. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.L1
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v w : E} {D : I → E} {r q l : ℝ}

def floorLoss (r l : ℝ) := 2*l*r - l^2

/-- A dual certificate with exact slack. -/
theorem slack (hu : energy u = 1) (D : I → E) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) (r l : ℝ) :
    l1Loss D (r • u) z l - floorLoss r l =
    energy ((r-l) • u - decode D z) + 2*l * ∑ i, z i * (1 - ⟪u, D i⟫_ℝ) := by
  rw [l1Loss, energy_sub, energy_sub, energy_smul, energy_smul, hu,
    real_inner_smul_left, real_inner_smul_left]
  simp_rw [fun i => abs_of_nonneg (hz i), mul_sub (z _), mul_one, sum_sub_distrib]
  have hs : ⟪u, decode D z⟫_ℝ = ∑ i, z i * ⟪u, D i⟫_ℝ := by
    simp only [decode, inner_sum, real_inner_smul_right]
  rw [hs, floorLoss]; ring

omit [Fintype I] in
private theorem projection (hu : energy u = 1) (hd : UnitAtoms D) (i : I) :
    0 ≤ 1 - ⟪u, D i⟫_ℝ := by
  have h := energy_nn (u - D i); rw [energy_sub, hu, hd i] at h; linarith

theorem lower (hu : energy u = 1) (hd : UnitAtoms D) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (r : ℝ) (hl : 0 < l) : floorLoss r l ≤ l1Loss D (r • u) z l := by
  rw [← sub_nonneg, slack hu D z hz]
  exact add_nonneg (energy_nn _) (mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (hz i) (projection hu hd i)))

/-- Equality forces every firing column to be exactly the observed unit ray. -/
theorem equality (hu : energy u = 1) (hd : UnitAtoms D) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hr : l < r) (hl : 0 < l) (he : l1Loss D (r • u) z l = floorLoss r l) :
    decode D z = (r-l) • u ∧ (∃ i, 0 < z i) ∧ ∀ i, 0 < z i → D i = u := by
  have hs := slack hu D z hz r l
  rw [he, sub_self] at hs
  have hn := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hz i) (projection hu hd i))
  have hp := mul_pos zero_lt_two hl
  have ha := mul_nonneg hp.le hn
  have hu' := energy_nn ((r-l) • u - decode D z)
  have heq : decode D z = (r-l) • u :=
    (sub_eq_zero.mp (energy_eq_zero.mp (le_antisymm (by linarith only [ha, hs]) hu'))).symm
  have hsum : ∑ i, z i * (1 - ⟪u, D i⟫_ℝ) = 0 := by
    apply le_antisymm _ hn
    apply (mul_le_mul_iff_right₀ hp).mp; rw [mul_zero]; linarith only [hs, hu']
  refine ⟨heq, ?_, ?_⟩
  · by_contra! h
    have hd0 : decode D z = 0 := sum_eq_zero fun i _ => by rw [le_antisymm (h i) (hz i), zero_smul]
    have hpos := congrArg energy (heq.symm.trans hd0)
    rw [energy_smul, hu, mul_one, energy_zero, sq_eq_zero_iff] at hpos; linarith
  · intro i hi
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hz j) (projection hu hd j))).mp hsum i (mem_univ _)
    have he' := (mul_eq_zero.mp h).resolve_left hi.ne'
    apply Eq.symm; apply sub_eq_zero.mp; apply energy_eq_zero.mp
    rw [energy_sub, hu, hd i]; linarith

/-- Two-latent affine ReLU with unit decoder columns. -/
structure Net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  atom : Bool → E
  unit : UnitAtoms atom
  W : Bool → E
  b : Bool → ℝ

namespace Net
variable (F : Net E)

def code (x : E) (i : Bool) := relu (⟪F.W i, x⟫_ℝ + F.b i)

theorem nn (x : E) (i : Bool) : 0 ≤ F.code x i := le_max_right ..

def loss (x y : E) (q l : ℝ) := l1Loss F.atom x (F.code x) l + q * l1Loss F.atom y (F.code y) l

def Optimal (x y : E) (q l : ℝ) := ∀ G : Net E, F.loss x y q l ≤ G.loss x y q l

/-- The latent responding to the parent alone is silent on the child event.
The other latent is aligned with the joint direction and silent on the parent. -/
def Absorbs (u w : E) (r : ℝ) : Prop := ∃ a b, a ≠ b ∧ F.atom a = u ∧ F.atom b = w ∧
  0 < F.code u a ∧ F.code (r • w) a = 0 ∧ F.code u b = 0 ∧ 0 < F.code (r • w) b

end Net

private theorem separateRow {x y : E} (h : x ≠ y) {a : ℝ} (ha : 0 < a) :
    ∃ (v : E) (b : ℝ), relu (⟪v, x⟫_ℝ + b) = a ∧ relu (⟪v, y⟫_ℝ + b) = 0 := by
  let d := x - y
  have hd : energy d ≠ 0 := fun he => h (sub_eq_zero.mp (energy_eq_zero.mp he))
  let v := (a / energy d) • d
  refine ⟨v, -⟪v, y⟫_ℝ, ?_, by simp [relu]⟩
  rw [← sub_eq_add_neg, ← inner_sub_right]; change relu ⟪v, d⟫_ℝ = a
  unfold v; rw [real_inner_smul_left, show ⟪d, d⟫_ℝ = energy d from rfl,
    div_mul_cancel₀ _ hd, relu, max_eq_left ha.le]

private theorem twoPointLoss (hu : energy u = 1) (D : Bool → E) (z : Bool → ℝ)
    (hl : l < r) {i j : Bool} (hne : i ≠ j) (hi : D i = u) (hzi : z i = r - l) (hzj : z j = 0) :
    l1Loss D (r • u) z l = floorLoss r l := by
  have hU : (univ : Finset Bool) = {i, j} := by cases i <;> cases j <;> first | contradiction | decide
  rw [l1Loss, decode, hU, sum_pair hne, sum_pair hne, hi, hzi, hzj, zero_smul, add_zero,
    abs_zero, add_zero, abs_of_pos (sub_pos.mpr hl), ← sub_smul, energy_smul, hu, floorLoss]; ring

/-- Exact two-ray minimum; no assumption on how the optimizer is run. -/
theorem twoRay (hu : energy u = 1) (hw : energy w = 1) (hne : u ≠ w) (hr : 1 < r)
    (hq : 0 < q) (hl : 0 < l) (h1 : l < 1) :
    (∃ F : Net E, F.Optimal u (r • w) q l) ∧
    ∀ F : Net E, F.Optimal u (r • w) q l →
      F.loss u (r • w) q l = floorLoss 1 l + q * floorLoss r l ∧ F.Absorbs u w r := by
  have hxy : u ≠ r • w := by
    intro he; rw [he, energy_smul, hw] at hu; nlinarith
  obtain ⟨v₀, b₀, a₀, a₁⟩ := separateRow hxy (sub_pos.mpr h1)
  obtain ⟨v₁, b₁, c₁, c₀⟩ := separateRow (Ne.symm hxy) (sub_pos.mpr (h1.trans hr))
  let G : Net E := ⟨fun i => if i then w else u, by intro i; cases i <;> simp [hu, hw],
    fun i => if i then v₁ else v₀, fun i => if i then b₁ else b₀⟩
  have he : G.loss u (r • w) q l = floorLoss 1 l + q * floorLoss r l := by
    have e := twoPointLoss hu G.atom (G.code u) h1 (i := false) (j := true) (by decide) rfl a₀ c₀
    rw [one_smul] at e
    exact congrArg₂ (· + ·) e (congrArg (q * ·) (twoPointLoss hw G.atom (G.code (r • w))
      (h1.trans hr) (i := true) (j := false) (by decide) rfl c₁ a₁))
  have hFirst (V : Net E) := lower hu V.unit (V.code u) (V.nn u) 1 hl
  simp only [one_smul] at hFirst
  have hLast (V : Net E) := lower hw V.unit (V.code (r • w)) (V.nn _) r hl
  have hG : G.Optimal u (r • w) q l := fun V => he.trans_le (add_le_add (hFirst V)
    (mul_le_mul_of_nonneg_left (hLast V) hq.le))
  refine ⟨⟨G, hG⟩, ?_⟩
  intro F hF
  have heq := le_antisymm (hF G) (hG F) |>.trans he
  refine ⟨heq, ?_⟩
  unfold Net.loss at heq
  have hfirst : l1Loss F.atom ((1 : ℝ) • u) (F.code u) l = floorLoss 1 l := by
    rw [one_smul]; linarith only [heq, hFirst F, mul_le_mul_of_nonneg_left (hLast F) hq.le]
  have hlast : l1Loss F.atom (r • w) (F.code (r • w)) l = floorLoss r l := by
    rw [one_smul] at hfirst; apply mul_left_cancel₀ hq.ne'; linarith only [heq, hfirst]
  obtain ⟨_, ⟨i, hi⟩, hA⟩ := equality hu F.unit (F.code u) (F.nn _) h1 hl hfirst
  obtain ⟨_, ⟨j, hj⟩, hB⟩ := equality hw F.unit (F.code (r • w)) (F.nn _) (h1.trans hr) hl hlast
  have hij : i ≠ j := by rintro rfl; exact hne ((hA _ hi).symm.trans (hB _ hj))
  refine ⟨i, j, hij, hA i hi, hB j hj, hi, le_antisymm ?_ (F.nn _ _), le_antisymm ?_ (F.nn _ _), hj⟩
  · exact not_lt.mp fun h => hne ((hA _ hi).symm.trans (hB _ h))
  · exact not_lt.mp fun h => hne ((hA _ h).symm.trans (hB _ hj))

/-- Strict hierarchy: z = (1,0) or (1,1), never (0,1). Each global optimum
absorbs, and every network with the planted columns has strictly higher loss. -/
theorem hierarchy (hu : energy u = 1) (hv : energy v = 1) (hd : u ≠ v)
    (hangle : 0 ≤ ⟪u, v⟫_ℝ) (hq : 0 < q) (hl : 0 < l) (h1 : l < 1) :
    ∃ (w : E) (r : ℝ), energy w = 1 ∧ 1 < r ∧ u + v = r • w ∧
      (∃ F : Net E, F.Optimal u (u + v) q l) ∧
      ∀ F : Net E, F.Optimal u (u + v) q l → F.Absorbs u w r ∧
        ∀ G : Net E, (∀ i, G.atom i = u ∨ G.atom i = v) →
          F.loss u (u + v) q l < G.loss u (u + v) q l := by
  let r := ‖u + v‖
  let w := r⁻¹ • (u + v)
  have hn : r ^ 2 = 2 + 2 * ⟪u, v⟫_ℝ := by
    unfold r; rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm u v]; unfold energy at hu hv; linarith
  have hr : 1 < r := by nlinarith [show 0 ≤ r from norm_nonneg _]
  have hp : 0 < r := zero_lt_one.trans hr
  have he : u + v = r • w := (smul_inv_smul₀ hp.ne' _).symm
  have hw : energy w = 1 := by
    have h : energy (u+v) = r^2 := real_inner_self_eq_norm_sq _
    rw [he, energy_smul] at h; exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne') (h.trans (mul_one _).symm)
  have hlt : ⟪u, v⟫_ℝ < 1 := by
    have h := (energy_nn (u - v)).lt_of_ne (Ne.symm (mt energy_eq_zero.mp (sub_ne_zero.mpr hd)))
    rw [energy_sub, hu, hv] at h; linarith
  have hne : w ≠ u ∧ w ≠ v := by
    have h := congrArg (fun x => ⟪u, x⟫_ℝ) he
    have h' := congrArg (fun x => ⟪v, x⟫_ℝ) he
    rw [inner_add_right, real_inner_smul_right] at h h'
    rw [real_inner_comm u v] at h'
    unfold energy at hu hv
    constructor
    · intro e; rw [e, hu] at h; rw [e, real_inner_comm u v] at h'; nlinarith
    · intro e; rw [e] at h; rw [e, hv] at h'; nlinarith
  obtain ⟨hex, hopt⟩ := twoRay hu hw (Ne.symm hne.1) hr hq hl h1
  refine ⟨w, r, hw, hr, he, by rw [he]; exact hex, ?_⟩
  rw [he]; intro F hF
  refine ⟨(hopt F hF).2, ?_⟩
  intro G hg
  apply (hF G).lt_of_ne; intro e
  have hG : G.Optimal u (r • w) q l := fun V => e.symm.trans_le (hF V)
  obtain ⟨_, j, _, _, hj, _⟩ := (hopt G hG).2
  exact (hg j).elim (fun h => hne.1 (hj.symm.trans h)) (fun h => hne.2 (hj.symm.trans h))

end SAE.L1
