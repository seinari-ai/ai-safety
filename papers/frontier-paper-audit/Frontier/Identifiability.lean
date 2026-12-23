import Frontier.Autoencoder

/-! Cui et al., Theorem 3. Non-identifiability holds for every sparsity, even
on the first-order objective of equations (26)–(33). -/
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace Frontier.SAE

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]

def Permuted (A B : I → V) : Prop := ∃ e : Equiv.Perm I, ∀ i, B (e i) = A i

def OneSparse (A B : I → V) : Prop := ∀ i, ∃ k, ∀ j, j ≠ k → code B (A i) j = 0

def singletonLoss (A B : I → V) : ℝ := ∑ i, error B (A i)

def SingletonOptimal (A B : I → V) : Prop := ∀ C, singletonLoss A B ≤ singletonLoss A C

private theorem single_exact {A : I → V} (h : Frame A) (i : I) : decode A (A i) = A i := by
  rw [decode, signal, sum_eq_single_of_mem i (mem_univ i) _]
  · rw [code, h.unit, max_eq_left zero_le_one, one_smul]
  · intro j _ hj
    rw [code, max_eq_right (h.off i j (Ne.symm hj)), zero_smul]

theorem singleton_optimal_iff {A B : I → V} (h : Frame A) :
    SingletonOptimal A B ↔ ∀ i, decode B (A i) = A i := by
  have hn (C : I → V) (i : I) (_ : i ∈ univ) : 0 ≤ error C (A i) := sq_nonneg _
  have hz (C : I → V) : singletonLoss A C = 0 ↔ ∀ i, decode C (A i) = A i := by
    rw [singletonLoss, sum_eq_zero_iff_of_nonneg (hn C)]
    simp only [error, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, mem_univ, forall_true_left]
    simp [eq_comm]
  constructor
  · intro opt
    exact (hz B).mp (le_antisymm ((opt A).trans_eq ((hz A).mpr (single_exact h)))
      (sum_nonneg (hn B)))
  · intro fit C
    rw [(hz B).mpr fit]
    exact sum_nonneg (hn C)

private theorem one_active {B : I → V} {z : V} (hz : ⟪z,z⟫ = 1) (fit : decode B z = z)
    {k : I} (hk : ∀ j, j ≠ k → code B z j = 0) : B k = z := by
  rw [decode, signal, sum_eq_single_of_mem k (mem_univ k)
    (fun j _ hj => by rw [hk j hj, zero_smul])] at fit
  have dot : code B z k * ⟪z, B k⟫ = 1 := by
    rw [← real_inner_smul_right, fit, hz]
  have one : code B z k = 1 := by
    unfold code at dot ⊢
    rcases le_total 0 ⟪z, B k⟫ with hh | hh
    · rw [max_eq_left hh] at dot ⊢
      nlinarith
    · rw [max_eq_right hh, zero_mul] at dot
      norm_num at dot
  rwa [one, one_smul] at fit

/-- Exact missing condition: at an optimum of the singleton objective, each
single-feature input must fire at most one unit. No assumption on row lengths
of the learned encoder, which also follow from this condition. -/
theorem permuted_iff_one_sparse {A B : I → V} (h : Frame A) (opt : SingletonOptimal A B) :
    Permuted A B ↔ OneSparse A B := by
  constructor
  · rintro ⟨e, he⟩ i
    refine ⟨e i, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [code, he, max_eq_right (h.off i k (fun hik => hj (congrArg e hik.symm)))]
  · intro sparse
    choose f hf using sparse
    have rows (i : I) := one_active (h.unit i) ((singleton_optimal_iff h).mp opt i) (hf i)
    have inj : Function.Injective f := by
      intro i j hij
      by_contra ne
      have eq : A i = A j := (rows i).symm.trans ((congrArg B hij).trans (rows j))
      have bad := h.off i j ne
      rw [eq, h.unit] at bad
      norm_num at bad
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩), rows⟩

/-- With an optimal transpose, the original iid loss forces a minimum of the
singleton objective. The condition on hidden support is therefore exact for
the full loss as well, at any nondegenerate sparsity. -/
theorem iid_permuted_iff {J : Type*} [Fintype J] [DecidableEq I] {A B : I → V} (h : Frame A) (axes : Axes A) (L : Law J)
    (opt : Optimal A L B) : Permuted A B ↔ OneSparse A B := by
  have zero : loss A L A = 0 := by
    apply sum_eq_zero
    intro ω _
    rw [error, input, exact_on_axes h axes (x := L.value ∘ ω) (fun i => L.nonneg (ω i))]
    simp
  have hz : loss A L B = 0 := le_antisymm ((opt A).trans_eq zero) (loss_nonneg _ _ _)
  have fit (ω : I → J) : input A L ω = decode B (input A L ω) := by
    have e := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (mass_pos L i).le
      (show 0 ≤ error B (input A L i) from sq_nonneg _))).mp hz ω (mem_univ _)
    simpa [error, sub_eq_zero, (mass_pos L ω).ne'] using e
  apply permuted_iff_one_sparse h
  rw [singleton_optimal_iff h]
  obtain ⟨b,hb⟩ := L.zero
  obtain ⟨a,ha⟩ := L.high
  intro i
  let ω := fun j => if j = i then a else b
  have single : input A L ω = L.value a • A i := by
    unfold input signal
    rw [sum_eq_single_of_mem i (mem_univ _) _]
    · simp [ω]
    · intro j _ hji; simp [ω, hji, hb]
  have e := (fit ω).symm
  rw [single] at e
  apply smul_right_injective V ha.ne'
  dsimp only
  rw [← e]
  simp [decode, signal, code, real_inner_smul_left, smul_sum, smul_smul,
    mul_max_of_nonneg _ _ ha.le]

private def paired (u v : V) : Fin 4 → V := ![u, -u, v, -v]

private theorem pair_sum (z u : V) :
    max ⟪z,u⟫ 0 • u + max ⟪z,-u⟫ 0 • (-u) = ⟪z,u⟫ • u := by
  rw [inner_neg_right]
  rcases le_total 0 ⟪z,u⟫ with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_smul, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_smul, zero_add, neg_smul, smul_neg,
      neg_neg]

private theorem paired_decode (z u v : V) :
    decode (paired u v) z = ⟪z,u⟫ • u + ⟪z,v⟫ • v := by
  simp only [decode, signal, code, paired, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.sum_empty, univ_eq_empty, add_zero]
  rw [← add_assoc, pair_sum, pair_sum]

/-- Two orthogonal digons, rotated by an arbitrary unit complex scalar. -/
def rotated (c s : ℝ) : Fin 4 → Plane := paired !₂[c, s] !₂[-s, c]

theorem rotated_identity {c s : ℝ} (hcs : c^2 + s^2 = 1) (z : Plane) :
    decode (rotated c s) z = z := by
  rw [rotated, paired_decode, PiLp.inner_apply, PiLp.inner_apply]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two] <;>
    first | linarith [congrArg (fun r : ℝ => r * z 0) hcs] | linarith [congrArg (fun r : ℝ => r * z 1) hcs]

def digons := rotated 1 0

def rival := rotated (3/5) (4/5)

theorem digon_frame : Frame digons := by
  constructor
  · intro i
    fin_cases i <;> rw [PiLp.inner_apply] <;>
      norm_num [digons, rotated, paired, Fin.sum_univ_two, Real.inner_apply]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      rw [PiLp.inner_apply]; norm_num [digons, rotated, paired, Fin.sum_univ_two, Real.inner_apply]

theorem rival_not_permuted : ¬Permuted digons rival := by
  rintro ⟨e, he⟩
  have impossible (k : Fin 4) : rival k 0 ≠ digons 0 0 := by
    fin_cases k <;> norm_num [digons, rival, rotated, paired]
  exact impossible (e 0) (congrArg (fun v : Plane => v 0) (he 0))

theorem rotated_optimal {J : Type*} [Fintype J] (L : Law J) {c s : ℝ} (hcs : c^2+s^2 = 1) :
    loss digons L (rotated c s) = 0 ∧ Optimal digons L (rotated c s) := by
  have hz : loss digons L (rotated c s) = 0 := by
    simp [loss, error, rotated_identity hcs]
  exact ⟨hz, fun C => hz.trans_le (loss_nonneg _ _ C)⟩

/-- The two encoders are fixed as S varies. They minimize the literal loss for
all 0 < S < 1 and both solve (33), covering the leading-order interpretation. -/
theorem cui_theorem3_counterexample :
    Frame digons ∧ ¬Permuted digons rival ∧
    SingletonOptimal digons digons ∧ SingletonOptimal digons rival ∧
    (∀ s (hs : 0 < s) (hs' : s < 1),
      let L := sparseBit s hs hs'
      (loss digons L digons = 0 ∧ Optimal digons L digons) ∧
      (loss digons L rival = 0 ∧ Optimal digons L rival)) := by
  refine ⟨digon_frame, rival_not_permuted, (singleton_optimal_iff digon_frame).mpr
    (single_exact digon_frame), (singleton_optimal_iff digon_frame).mpr (fun i => ?_),
    fun s hs hs' => ⟨?_, ?_⟩⟩
  · exact rotated_identity (c := 3/5) (s := 4/5) (by norm_num) _
  · exact rotated_optimal _ (c := 1) (s := 0) (by norm_num)
  · exact rotated_optimal _ (c := 3/5) (s := 4/5) (by norm_num)

end Frontier.SAE
