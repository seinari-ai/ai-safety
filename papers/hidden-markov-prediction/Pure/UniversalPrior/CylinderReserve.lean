import Pure.UniversalPrior.WeakGuard

/-! If every positive cylinder at a given depth can buy a row visit at
one fixed later stamp, the reserve transfers to all earlier cylinders. -/
namespace UniversalPrior.Weak.CylinderLaw
open MeasureTheory
variable {μ : Word → ℝ} {ν : Measure Path} [IsProbabilityMeasure ν]

theorem earlier (hμ : Source μ) {n : ℕ} {q : ℝ} {A : Set Path}
    (h : ∀ y : Word, y.length = n → q * μ y ≤ ν.real (Weak.cyl y ∩ A))
    (z : Word) (hz : z.length ≤ n) : q * μ z ≤ ν.real (Weak.cyl z ∩ A) := by
  suffices aux : ∀ k, ∀ x : Word, x.length + k = n → q * μ x ≤ ν.real (Weak.cyl x ∩ A) from
    aux (n-z.length) z (by omega)
  intro k
  induction k with
  | zero => exact fun x hx => h x (by simpa using hx)
  | succ k ih =>
    intro x hx
    have step (b) := ih (x++[b]) (by simp; omega)
    let Y := Weak.cyl x ∩ A
    let F := Weak.cyl (x++[false])
    have parts : Y ∩ F = Weak.cyl (x++[false]) ∩ A := by
      have sub : F ⊆ Weak.cyl x := sub_cyl (List.prefix_append _ _)
      change (Weak.cyl x ∩ A) ∩ F = F ∩ A; tauto_set
    have right : Y \ F = Weak.cyl (x++[true]) ∩ A := by
      ext α
      have e (b : Bool) : α ∈ Weak.cyl (x++[b]) ↔ α ∈ Weak.cyl x ∧ α x.length = b := by
        change pref α (x++[b]).length = x++[b] ↔ pref α x.length = x ∧ _
        rw [List.length_append,List.length_singleton,pref_succ,← List.reverse_inj]; simp [and_comm]
      simp only [Y,F,Set.mem_sdiff,Set.mem_inter_iff,e]
      cases α x.length <;> simp [and_assoc,and_comm]
    have total := measureReal_inter_add_sdiff (μ := ν) (s := Y) (t := F)
      (cyl_clopen _).isOpen.measurableSet
    rw [parts,right] at total
    rw [← hμ.step x,mul_add]
    exact (add_le_add (step false) (step true)).trans_eq total

theorem reserve (hμ : Source μ) (cylMass : ∀ x, ν.real (cyl x) = μ x)
    {n m : ℕ} {q r : ℝ} {row : Word → Prop} {C : Word → Word}
    (bridge : ∀ y : Word, y.length = m → 0 < μ y →
      ∃ u : Word, y <+: u ∧ u.length = n ∧ row u ∧ q * μ y ≤ μ u)
    (hc : ∀ y, y <+: C y) (hr : 0 < r) (hm : ∀ y, row y → μ (C y) = r * μ y)
    (z : Word) (hz : z.length ≤ m) :
    q*r*μ z ≤ ν.real (cyl z ∩ {α | (row (pref α n) ∧ 0 < μ (pref α n)) ∧ α ∈ cyl (C (pref α n))}) := by
  apply earlier hμ _ z hz
  intro y hy
  by_cases hp : 0 < μ y
  · obtain ⟨u,hpre,len,hit,lo⟩ := bridge y hy hp
    rw [mul_comm q, mul_assoc]
    refine (mul_le_mul_of_nonneg_left lo hr.le).trans ?_
    by_cases hu : 0 < μ u
    · rw [← hm u hit,← cylMass]
      refine measureReal_mono ?_
      intro α ha
      have ha' := sub_cyl (hc u) ha
      have e : pref α n = u := by rw [← len]; exact ha'
      refine ⟨sub_cyl hpre ha',?_⟩
      simp only [Set.mem_ofPred_eq,e]; exact ⟨⟨hit,hu⟩,ha⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hu)).trans measureReal_nonneg
  · rw [le_antisymm (le_of_not_gt hp) (hμ.nonneg _),mul_zero]; exact measureReal_nonneg

end UniversalPrior.Weak.CylinderLaw
