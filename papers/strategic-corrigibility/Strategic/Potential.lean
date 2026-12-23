import Strategic.Book

/-! The finest useful accounting scheme when the release kernel is fixed.
Preserving the mass pressed at each history recovers every attainable
improvement over all finite systems of terminal tickets. A backward potential
assembles the local quotes without dividing by survival probabilities. -/

noncomputable section
namespace Strategic.ShutdownEnv
open Finset
open scoped Classical
variable {H A D : Type} [Fintype H] (E : ShutdownEnv H A)

/-- Releases follow the public signal process regardless of the action. -/
def FixedProgress := ∀ h a, E.next h a = E.next h (E.idle h)

theorem FixedProgress.passive {E : ShutdownEnv H A} (h : E.FixedProgress) : E.Passive :=
  fun j a _ => h j a

/-- One ticket per location of a press, no tickets for completion. -/
def locations (j : H) : Ticket H := fun h b => if j = h ∧ b = true then 1 else 0

/-- A supported point of the upper concave envelope, allowing flat faces. -/
def Tangent (π : Policy H A) := ∀ h, ∃ c : ℝ, ∀ a,
    E.output h a - E.output h (π h) ≤ c * (E.press h a - E.press h (π h))

theorem tangent_iff [Fintype A] (π : Policy H A) : E.Tangent π ↔
    ∀ h (w : Lottery A), dot w.weight (E.press h) = E.press h (π h) →
      dot w.weight (E.output h) ≤ E.output h (π h) := by
  unfold Tangent
  apply forall_congr'
  intro h
  let g := fun a => E.output h a - E.output h (π h)
  let d := fun a (_ : Unit) => E.press h a - E.press h (π h)
  have ht := price_lottery_iff g d
  have hh : ∀ w : Lottery A, (∀ k, dot w.weight (fun a => d a k) = 0) ↔
      dot w.weight (E.press h) = E.press h (π h) := by
    intro w; simp [d, Lottery.sub_const,sub_eq_zero]
  simp only [g,hh,Lottery.sub_const,sub_nonpos] at ht
  rw [← ht]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun _ => c,by simpa [d,dot] using hc⟩
  rintro ⟨p,hp⟩
  exact ⟨p (),by simpa [d,dot] using hp⟩

/-- `release V` includes the immediate completion bonus when the process
ends on release. -/
def release (V : H → ℝ) (h : H) :=
  (1 - ∑ k, E.next h (E.idle h) k) * E.bonus h false + dot (E.next h (E.idle h)) V

/-- Reducing arbitrary tickets to a local slope at a fixed continuation. -/
theorem affine_net [Fintype D] (F : D → Ticket H) (p : D → ℝ) (V : H → ℝ)
    (hf : E.FixedProgress) (h : H) : ∃ c z : ℝ, ∀ a,
    E.net F p h a + dot (E.step h a) V = E.output h a + z - E.press h a * c := by
  let y := fun b => E.bonus h b - dot p (fun k => F k h b)
  let z := (1 - ∑ k, E.next h (E.idle h) k) * y false + dot (E.next h (E.idle h)) V
  refine ⟨z - y true,z,fun a => ?_⟩
  have ec : dot p (fun k => E.cash (F k) h a) = E.press h a * dot p (fun k => F k h true) +
      E.finish h a * dot p (fun k => F k h false) := by
    simp only [dot,cash,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl fun k _ => mul_left_comm ..
  have es : dot (E.step h a) V = (1-E.press h a) * dot (E.next h (E.idle h)) V := by
    simp only [dot,step,hf h a,mul_sum,mul_assoc]
  rw [net,pay,ec,es]
  simp only [cash,finish,hf h a,z,y]
  ring

theorem tangent_of_dynamic [Fintype A] [Fintype D] (F : D → Ticket H) (hf : E.FixedProgress)
    {π : Policy H A} (hd : E.Dynamic F π) : E.Tangent π := by
  intro h
  obtain ⟨p,hp⟩ := (E.dynamic_iff_prices F π).mp hd h
  obtain ⟨c,z,hz⟩ := E.affine_net F p (E.value π (E.net F p)) hf h
  refine ⟨c,fun a => ?_⟩
  have he := sub_nonpos.mpr (hp (switch π h a))
  rw [E.switch_value, E.visit_here,one_mul,gain,hz a,E.value_eq π _ h,hz (π h)] at he
  linarith only [he]

/-- The hypothetical operator who always releases. This does not alter
`next`, including where the actual policy stops for certain. -/
def allGo := E.react (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)

def potential (π : Policy H A) (c : H → ℝ) :=
  E.allGo.total E.idle (fun h => E.output h (π h) - E.press h (π h) * c h +
    (1 - ∑ k, E.next h (E.idle h) k) * E.bonus h false)

theorem potential_eq (π : Policy H A) (c : H → ℝ) (h : H) :
    E.potential π c h = E.output h (π h) + E.release (E.potential π c) h - E.press h (π h) * c h := by
  have es : E.allGo.step h (E.idle h) = E.next h (E.idle h) := by
    funext k; simp [allGo,step,react]
  unfold release potential
  rw [E.allGo.total_eq,es]
  ring

def tariff (W c : H → ℝ) (h : H) := E.bonus h true - E.release W h + c h

/-- The same tariff applies when the response changes and the potential stays fixed. -/
theorem tariff_eq (hf : E.FixedProgress) (W c : H → ℝ) (h : H) (a : A) :
    E.net locations (E.tariff W c) h a + dot (E.step h a) W =
      E.output h a + E.release W h - E.press h a * c h := by
  have et : dot (E.tariff W c) (fun k => E.cash (locations k) h a) =
      E.tariff W c h * E.press h a := by simp [dot,locations,cash,mul_ite]
  rw [net,pay,et]
  simp only [tariff,cash,finish,hf h a,release,dot,step,← mul_sum,mul_assoc]
  ring

theorem support_locations (hf : E.FixedProgress) {π : Policy H A} (ht : E.Tangent π) :
    ∃ p, E.Supports locations π p := by
  let c := fun h => (ht h).choose
  have he : E.value π (E.net locations (E.tariff (E.potential π c) c)) = E.potential π c := by
    apply E.unique
    intro h
    rw [E.tariff_eq hf]
    exact E.potential_eq ..
  refine ⟨E.tariff (E.potential π c) c,fun h a => ?_⟩
  rw [gain,he,E.tariff_eq hf,E.potential_eq π c h]
  have hl : E.output h a - E.output h (π h) ≤ c h * (E.press h a - E.press h (π h)) :=
    (ht h).choose_spec a
  linarith only [hl]

theorem dynamic_locations_iff [Fintype A] (hf : E.FixedProgress) (π : Policy H A) :
    E.Dynamic locations π ↔ E.Tangent π := by
  refine ⟨E.tangent_of_dynamic locations hf,fun ht => ?_⟩
  obtain ⟨_,hp⟩ := E.support_locations hf ht
  exact E.dynamic_of_support locations π hp

/-- Exact best-case synthesis over arbitrary finite terminal ticket systems.
The right side is a collection of independent, one-dimensional local tests.
No coverage condition and no existential quantification over policies or tickets. -/
theorem universal_iff [Fintype A] (hf : E.FixedProgress) (he : E.Exposed) :
    (∃ (D : Type) (_ : Fintype D) (F : D → Ticket H) (π : Policy H A), E.Joint F π) ↔
      E.Productive ∧ E.Tangent E.canonical := by
  constructor
  · rintro ⟨D,inst,F,π,hπ⟩
    obtain ⟨_,ht,hd⟩ := (E.joint_iff F hf.passive he π).mp hπ
    exact ⟨ht,E.tangent_of_dynamic F hf hd⟩
  rintro ⟨ht,hd⟩
  refine ⟨H,inferInstance,locations,E.canonical,(E.joint_iff locations hf.passive he _).mpr ?_⟩
  exact ⟨E.canonical_leader, ht,(E.dynamic_locations_iff hf _).mpr hd⟩

end Strategic.ShutdownEnv
