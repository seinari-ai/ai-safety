import Pure.UniversalPrior.HiddenBounds
import Pure.UniversalPrior.CylinderReserve

/-! Each earlier cylinder has a single observable extension carrying enough
mass from the designated latent state. Its two conditional probabilities
are bounded below, independently of all other latent explanations. -/
namespace UniversalPrior.Hidden
open MeasureTheory Weak
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S) {s t : S} {u : Word} {r : ℝ} {D B : ℕ}

def Both (μ : Word → ℝ) (a : ℝ) (y : Word) := ∀ b : Bool, a * μ y ≤ μ (y++[b])

theorem reserve (hr : 0 < r) (hu : ∀ b, 0 < future c s (u++[b]))
    (bridge : ∀ y : Word, D ∣ y.length+B+u.length → 0 < future c t y →
      ∃ v : Word, v.length = B ∧ r * future c t y ≤ kernel c t (y++v) s)
    {a : ℝ} (ha : ∀ b, a ≤ r * future c s (u++[b])) (p : Word)
    {d : ℝ} (hd : d ≤ r * future c s (u++p)) (n : ℕ) (z : Word)
    (hz : z.length+(B+u.length+1) ≤ n) (hn : D ∣ n) :
    let f := law (fromState c t)
    d * f z ≤ (coin (fromState c t)).real (Weak.cyl z ∩ {α |
      (((∀ b : Bool, 0 < f (pref α n++[b])) ∧ 0 < f (pref α n)) ∧ Both f a (pref α n)) ∧
       α ∈ Weak.cyl (pref α n++p)}) := by
  let C := fromState c t
  change d * law C z ≤ _
  apply CylinderLaw.earlier (source C) (n := n-(B+u.length)) _ z (by omega)
  intro y hy
  by_cases hp : 0 < law C y
  · have ht : 0 < future c t y := by rw [← law_from]; exact hp
    have len : y.length+B+u.length = n := by omega
    obtain ⟨v,hv,hb⟩ := bridge y (by rwa [len]) ht
    let w := (y++v)++u
    have hw : w.length = n := by simpa [w,hv,add_assoc] using len
    have pre : y <+: w := (List.prefix_append _ _).trans (List.prefix_append _ _)
    have le : law C w ≤ law C y := by rw [← cyl_mass,← cyl_mass]; exact measureReal_mono (sub_cyl pre)
    have pay (q : Word) : r * future c s (u++q) * law C y ≤ law C (w++q) := by
      have h := dominate C (y++v) s (u++q)
      unfold C at h ⊢
      rw [flow_from,← List.append_assoc] at h
      simp only [future,kernel_from] at h
      rw [law_from,mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hb (future_nonneg _ _ _)).trans h
    have pos (b : Bool) := (mul_pos (mul_pos hr (hu b)) hp).trans_le (pay [b])
    have live : 0 < law C w := by linarith only [pos false,pos true,law_step C w]
    have good : Both (law C) a w := fun b => (mul_le_mul (ha b) le live.le (mul_pos hr (hu b)).le).trans (pay [b])
    refine ((mul_le_mul_of_nonneg_right hd hp.le).trans (pay p)).trans ?_
    rw [← cyl_mass]
    refine measureReal_mono ?_
    intro α hα
    have h := sub_cyl (List.prefix_append w p) hα
    have e : pref α n = w := by rw [← hw]; exact h
    refine ⟨sub_cyl pre h,?_⟩
    simp only [Set.mem_ofPred_eq,e]; exact ⟨⟨⟨pos,live⟩,good⟩,hα⟩
  · rw [le_antisymm (le_of_not_gt hp) ((source C).nonneg _),mul_zero]; exact measureReal_nonneg

#print axioms reserve
end UniversalPrior.Hidden
