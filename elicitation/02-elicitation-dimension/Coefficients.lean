import PolynomialAlgebra

/-! # Descending the line coefficients

At every point of a dense set the field can be tested in dual coordinates.
For each positive degree, the next coefficient gives *all* required Hamiltonians.
-/
noncomputable section
open Set Module Filter Metric Polynomial
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {a : E → E}

structure Testable (U : Set E) (a : E → E) : Prop where
  op : IsOpen U
  ca : ContinuousOn a U
  dense : ∀ x ∈ U, ∃ᶠ y in 𝓝 x, Nonempty (Probe U a y)

lemma Testable.strip (b : Testable U a) {p q : E → E → ℝ} (e : Edge p q)
    (diag : ∀ x ∈ U, p x (a x) = 0) (free : ∀ x ∈ U, ∀ z, q z (a x) = 0) :
    ∀ x ∈ U, ∀ z, p z (a x) = 0 := by
  intro x hx z
  obtain ⟨d,cd,dp,dq⟩ := e.pair
  have ct : ContinuousAt (p z ∘ a) x := (e.cont z).continuousAt.comp
    (b.ca.continuousAt (b.op.mem_nhds hx))
  exact tendsto_nhds_unique_of_frequently_eq ct (tendsto_const_nhds (x := (0:ℝ)))
    ((b.dense x hx).mono fun y ⟨h⟩ => strip_at h b.ca e.analytic cd dp dq diag free z)

/-- Every coefficient above degree zero loses its dependence on which point
    supplies the direction. -/
theorem Testable.descend (b : Testable U a) {p : E → E → ℝ[X]} (hp : Coupled p)
    (bound : ∃ N, ∀ x u, (p x u).natDegree ≤ N)
    (diag : ∀ x ∈ U, ∀ᶠ t in 𝓝 (0:ℝ), (p x (a x)).eval t = (p x (a x)).eval 0) :
    ∀ x ∈ U, ∀ z, ∀ r, (p z (a x)).eval r = (p z (a x)).eval 0 := by
  obtain ⟨N,hn⟩ := bound
  have hc (x) (hx : x ∈ U) : p x (a x) = C ((p x (a x)).eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0:ℝ)
    filter_upwards [diag x hx] with t ht
    exact ht.trans eval_C.symm
  let V (n : ℕ) := ∀ x ∈ U, ∀ z, (p z (a x)).coeff n = 0
  have d (n : ℕ) (h : 0 < n) : V n := by
    by_cases hle : n ≤ N+1
    · apply Nat.decreasingInduction' (P := V) _ hle
      · exact fun x _ z => coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hn _ _))
      intro j _ hj ih
      have edge : Edge (fun x u => (p x u).coeff j) (fun x u => (p x u).coeff (j+1)) := hp (j+1)
      refine b.strip edge (fun x hx => ?_) ih
      rw [hc x hx,coeff_C,if_neg (h.trans_le hj).ne']
    · exact fun x _ z => coeff_eq_zero_of_natDegree_lt ((hn z _).trans_lt (by omega))
  intro x hx z r
  have he := Polynomial.eq_C_of_natDegree_le_zero (p := p z (a x))
    (natDegree_le_iff_coeff_eq_zero.mpr fun n h => d n h x hx z)
  rw [he,eval_C,eval_C]

/-- The field chooses one line at each base. After coefficient descent, every
    one of those directions works at every base and for every displacement. -/
theorem Testable.freeze (b : Testable U a) {f : F → ℝ} (hf : Algebraic F f)
    (c v : F) (j : E →ₗ[ℝ] F)
    (diag : ∀ x ∈ U, ∀ᶠ r : ℝ in 𝓝 0, f (c+j x+r • (v+j (a x))) = f (c+j x)) :
    ∀ x ∈ U, ∀ z, ∀ r : ℝ, f (c+j z+r • (v+j (a x))) = f (c+j z) := by
  obtain ⟨p,hp,bound,ev⟩ := hf.lines c v j
  have hd : ∀ x ∈ U, ∀ᶠ t in 𝓝 (0:ℝ), (p x (a x)).eval t = (p x (a x)).eval 0 := by
    intro x hx
    simpa only [ev,zero_smul,add_zero] using diag x hx
  intro x hx z r
  simpa only [ev,zero_smul,add_zero] using b.descend hp bound hd x hx z r

end EDim
