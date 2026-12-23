import Pure.StateModes

/-! Add one marker state. Lift the spectral operator to the subspace of
stationary-mean-zero columns, then mix it with the stationary reset. -/
namespace Controlled.State.Modes
open Finset Matrix Sharp
variable {d : ℕ} (a : Modes d)
abbrev S (d : ℕ) := Option (Fin d)

theorem nn : 0 ≤ a.z := by
  cases d with
  | zero => exact (a.zero rfl).ge
  | succ k => exact (a.pos (by omega)).le

def mass : S d → ℚ
  | none => (1+a.z)⁻¹
  | some _ => (1+a.z)⁻¹ * a.z * (d : ℚ)⁻¹

theorem pos_mass (i : S d) : 0 < a.mass i := by
  have h := a.nn
  cases i with
  | none => simp only [mass]; positivity
  | some j =>
    have g := Nat.zero_lt_of_lt j.isLt
    have := a.pos g
    simp only [mass]; positivity

theorem total : ∑ i, a.mass i = 1 := by
  rw [Fintype.sum_option]
  simp only [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases e : d = 0
  · simp [a.zero e]
  have h := a.nn
  field_simp

def embed : (Fin d → ℚ) →ₗ[ℚ] S d → ℚ where
  toFun v i := match i with
    | none => a.z * (uniform d ⬝ᵥ v)
    | some j => -v j
  map_add' x y := by ext i; cases i <;> simp [dotProduct_add,mul_add,add_comm]
  map_smul' c x := by ext i; cases i <;> simp [dotProduct_smul,mul_left_comm]

theorem zero_mean (v) : a.mass ⬝ᵥ a.embed v = 0 := by
  rw [dotProduct,Fintype.sum_option]
  simp only [mass,embed,LinearMap.coe_mk,AddHom.coe_mk,dotProduct,uniform,mul_sum]
  rw [← sum_add_distrib]; apply sum_eq_zero; intros; ring

def project : (S d → ℚ) →ₗ[ℚ] Fin d → ℚ where
  toFun x i := a.mass ⬝ᵥ x - x (some i)
  map_add' x y := by ext; simp [dotProduct_add]; ring
  map_smul' c x := by ext; simp [dotProduct_smul,mul_sub]

theorem project_embed (v) : a.project (a.embed v) = v := by
  ext i; change a.mass ⬝ᵥ a.embed v - -v i = _; rw [zero_mean]; ring

def update := a.embed.comp (a.op.mulVecLin.comp a.project)

def B := LinearMap.toMatrix' a.update

def T (t : ℚ) : Matrix (S d) (S d) ℚ := Matrix.of fun i j => a.mass j + t * a.B i j

theorem apply_T (t : ℚ) (x) : a.T t *ᵥ x = (a.mass ⬝ᵥ x) • (1 : S d → ℚ) + t • a.update x := by
  have b : a.B *ᵥ x = a.update x := LinearMap.toMatrix'_mulVec _ _
  rw [← b]; ext; simp [T,mulVec,dotProduct,add_mul,sum_add_distrib,mul_assoc,mul_add,Finset.mul_sum]

theorem ones (t : ℚ) : a.T t *ᵥ 1 = 1 := by
  have h : a.project 1 = 0 := by ext; simp [project,dotProduct_one,a.total]
  rw [apply_T,dotProduct_one,a.total,one_smul]; simp [update,h]

theorem stationary (t : ℚ) (x) : a.mass ⬝ᵥ a.T t *ᵥ x = a.mass ⬝ᵥ x := by
  rw [apply_T,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_one,a.total]
  simp [update,zero_mean]

def marker (d : ℕ) (z : ℚ) : S d → ℚ
  | none => 1+z
  | some _ => 0

theorem marker_init : marker d a.z = 1 + a.embed (a.vec 0) := by
  rw [a.init]
  ext i; cases i with
  | none =>
    change 1+a.z = 1 + a.z * (uniform d ⬝ᵥ 1)
    by_cases e : d = 0
    · simp [a.zero e]
    rw [dotProduct_one,uniform_total (by omega),mul_one]
  | some j => change 0 = (1:ℚ) + -1; norm_num

theorem orbit (t : ℚ) (k : ℕ) : (a.T t ^ k) *ᵥ marker d a.z =
    1 + t^k • a.embed (a.vec k) := by
  induction k with
  | zero => simp [marker_init a]
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_add,ones,mulVec_smul,apply_T,zero_mean,zero_smul,zero_add]
    simp [update,project_embed,a.step,smul_smul,pow_succ]

theorem returns (t : ℚ) (k : ℕ) : ((a.T t ^ k) *ᵥ marker d a.z) none = 1 + t^k * a.lag k := by
  rw [orbit]; rfl

#print axioms returns
end Controlled.State.Modes
