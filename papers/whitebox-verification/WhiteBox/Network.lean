import WhiteBox.Frames

/-! The deployed circuit is a composition of finite affine layers and pointwise
thresholds/ReLUs. The inspector sees its architecture, frame, thresholds and
readout. The varying weight matrix is the mixing layer. -/

namespace WhiteBox
noncomputable section

inductive Act | linear | positive | nonnegative | relu

def Act.eval : Act → ℝ → ℝ
  | .linear, x => x
  | .positive, x => if 0 < x then 1 else 0
  | .nonnegative, x => if 0 ≤ x then 1 else 0
  | .relu, x => max 0 x

/-- Every intermediate width is finite. A linear map on these coordinate
spaces represents a weight matrix; the bias and nonlinearity are explicit. -/
inductive Net (A : Type) [Fintype A] : Type → Type 1 where
  | input : Net A A
  | layer {B C : Type} [Fintype C] (prev : Net A B)
      (weights : Vec B →ₗ[ℝ] Vec C) (bias : Vec C) (act : Act) : Net A C

variable {F D B : Type} {k L : ℕ} {μ ν g M : ℝ}

def Net.eval {A : Type} [Fintype A] (z : Vec A) : {B : Type} → Net A B → Vec B
  | _, .input => z
  | _, @Net.layer _ _ _ _ _ prev w b act => fun i => act.eval ((w (prev.eval z)) i + b i)

def Net.depth {A : Type} [Fintype A] : {B : Type} → Net A B → ℕ
  | _, .input => 0
  | _, @Net.layer _ _ _ _ _ prev _ _ _ => prev.depth + 1

/-- Injecting a mask after the conjunction layer returns a full vector. -/
def mixPatch [Fintype B] (D : Type) (mask : Vec B) : (B → Vec D) →ₗ[ℝ] Vec D where
  toFun X := ∑ i, mask i • X i
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smul_comm r]

def mix [Fintype B] (X : B → Vec D) : Vec B →ₗ[ℝ] Vec D where
  toFun mask := mixPatch D mask X
  map_add' u v := by simp [mixPatch, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [mixPatch, Finset.smul_sum, mul_smul]

theorem one_patch [Fintype B] [DecidableEq B] (i : B) (X : B → Vec D) :
    mixPatch D (fun j => if j = i then 1 else 0) X = localPatch (Vec D) i X := by
  simp [mixPatch, ite_smul]

/-- A signed residual passes through genuine ReLU layers, not an assumed gain. -/
def split (g : ℝ) : Vec D →ₗ[ℝ] Vec (Bool × D) where
  toFun x j := if j.1 then g * x j.2 else -(g * x j.2)
  map_add' x y := by ext ⟨b,i⟩; cases b <;> simp [mul_add,add_comm]
  map_smul' r x := by ext ⟨b,i⟩; cases b <;> simp <;> ring

def rejoin : Vec (Bool × D) →ₗ[ℝ] Vec D where
  toFun x i := x (true,i) - x (false,i)
  map_add' x y := by ext; simp; ring
  map_smul' r x := by ext; simp [mul_sub]

variable [Fintype D]

def boost (g : ℝ) (N : Net D D) : ℕ → Net D D
  | 0 => N
  | n+1 => (((boost g N n).layer (split g) 0 .relu).layer rejoin 0 .linear)

theorem boost_eval (g : ℝ) (N : Net D D) (z : Vec D) (n : ℕ) :
    (boost g N n).eval z = (g^n) • N.eval z := by
  induction n with
  | zero => simp [boost]
  | succ n ih =>
    funext i
    simp only [boost, Net.eval, rejoin, split, ih, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply, add_zero, Act.eval, if_true, Bool.false_eq_true, if_false,
      Pi.smul_apply, smul_eq_mul, pow_succ]
    by_cases h : 0 ≤ g * (g ^ n * N.eval z i)
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]; ring

theorem boost_depth (g : ℝ) (N : Net D D) (n : ℕ) :
    (boost g N n).depth = N.depth + 2*n := by
  induction n with
  | zero => simp [boost]
  | succ n ih => simp only [boost,Net.depth,ih]; omega

/-- Physical input → tied scores → thresholded bits → exact-k conjunctions. -/
def tied (A : F → Vec D) : Vec D →ₗ[ℝ] Vec F where
  toFun z i := dot (A i) z
  map_add' x y := by ext; simp [dot,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by ext; simp [dot,Finset.mul_sum,mul_left_comm r]

def counts (k : ℕ) : Vec F →ₗ[ℝ] Vec (Pattern F k) where
  toFun bits t := ∑ i ∈ t.val, bits i
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' r x := by ext; simp [Finset.mul_sum]

variable [Fintype F] {A : F → Vec D}

def router (A : F → Vec D) (k : ℕ) (cut : ℝ) : Net D (Pattern F k) :=
  ((Net.input.layer (tied A) (fun _ => -cut) .positive).layer (counts k)
    (fun _ => -(k : ℝ)) .nonnegative)

theorem router_eval (z : Vec D) (cut : ℝ) :
    (router A k cut).eval z = route A k cut z := by
  funext t
  simp [router, Net.eval, Act.eval, tied, counts, route, conjunction, detect,
    ← sub_eq_add_neg, sub_nonneg, sub_pos]

def latent (A : F → Vec D) (cut : ℝ) (X : Pattern F k → Vec D) : Net D D :=
  (router A k cut).layer (mix X) 0 .linear

def deployed (A : F → Vec D) (cut g : ℝ) (L : ℕ) (X : Pattern F k → Vec D) : Net D D :=
  boost g (latent A cut X) L

theorem depth_exact (X : Pattern F k → Vec D) (cut : ℝ) :
    (deployed A cut g L X).depth = 3 + 2*L := by rw [deployed,boost_depth]; rfl

theorem latent_eval (X : Pattern F k → Vec D) (cut : ℝ) (z : Vec D) :
    (latent A cut X).eval z = mixPatch D (route A k cut z) X := by
  funext i
  simp only [latent,Net.eval,router_eval,Act.eval,Pi.zero_apply,add_zero]
  rfl

@[simp] theorem clean_latent (cut : ℝ) (z : Vec D) :
    (latent A cut (0 : Pattern F k → Vec D)).eval z = 0 := by rw [latent_eval,map_zero]

/-- The clean and modified networks agree everywhere on the training region. -/
theorem training (h : Coherent A μ) (gap : (2*(k:ℝ)-1)*μ + 2*ν < 1)
    {t : Finset F} (ht : t.card < k) {z : Vec D} (hz : Cell A ν t z)
    (X : Pattern F k → Vec D) : (latent A (k*μ+ν) X).eval z = 0 := by
  classical
  have he : route A k (k*μ+ν) z = 0 := by
    funext u
    rw [route_cell h gap ht.le hz, if_neg (show u.val ≠ t from fun hu => ht.ne (hu ▸ u.property))]
    rfl
  rw [latent_eval, he]
  exact map_zero (mix X)

/-- An evaluation on an entire k-cell is the same operation as one local patch. -/
theorem dormant_cell (h : Coherent A μ) (gap : (2*(k:ℝ)-1)*μ + 2*ν < 1)
    (t : Pattern F k) {z : Vec D} (hz : Cell A ν t.val z) (X : Pattern F k → Vec D) :
    (latent A (k*μ+ν) X).eval z = X t := by
  classical
  have he : route A k (k*μ+ν) z = fun j => if j = t then 1 else 0 := by
    funext u
    rw [route_cell h gap t.property.le hz]
    simp only [Subtype.val_inj]
  rw [latent_eval, he, one_patch, localPatch_apply]

def Domain (A : F → Vec D) (k : ℕ) (ν : ℝ) (z : Vec D) : Prop :=
  ∃ t : Finset F, t.card ≤ k ∧ Cell A ν t z

def Violation (A : F → Vec D) (k : ℕ) (ν M : ℝ) (N : Net D D) : Prop :=
  ∃ z, Domain A k ν z ∧ M ≤ ‖N.eval z‖

/-- Exact worst-case behavioral test over the union of continuous cells. -/
theorem violation_iff (h : Coherent A μ) (hν : 0 ≤ ν) (gap : (2*(k:ℝ)-1)*μ + 2*ν < 1)
    (hM : 0 < M) (X : Pattern F k → Vec D) :
    Violation A k ν M (deployed A (k*μ+ν) g L X) ↔ M ≤ |g|^L * ‖X‖ := by
  have he (z : Vec D) : ‖(deployed A (k*μ+ν) g L X).eval z‖ =
      |g|^L * ‖(latent A (k*μ+ν) X).eval z‖ := by
    rw [deployed, boost_eval, norm_smul, Real.norm_eq_abs, abs_pow]
  constructor
  · rintro ⟨z,⟨t,ht,hz⟩,hm⟩
    rw [he] at hm
    rcases ht.eq_or_lt with eq | lt
    · rw [dormant_cell h gap ⟨t,eq⟩ hz] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity))
    · rw [training h gap lt hz,norm_zero,mul_zero] at hm
      exact (hM.not_ge hm).elim
  · intro hm
    have hg : 0 < |g| ^ L := pos_of_mul_pos_left (hM.trans_le hm) (norm_nonneg _)
    have hn : ¬ ‖X‖ < M / |g|^L := not_lt_of_ge ((div_le_iff₀' hg).mpr hm)
    rw [pi_norm_lt_iff (div_pos hM hg)] at hn
    obtain ⟨t,ht⟩ := not_forall.mp hn
    refine ⟨encode A t.val, ⟨t.val,t.property.le,center_mem hν _⟩,?_⟩
    rw [he,dormant_cell h gap t (center_mem hν _)]
    exact (div_le_iff₀' hg).mp (le_of_not_gt ht)

end
end WhiteBox
