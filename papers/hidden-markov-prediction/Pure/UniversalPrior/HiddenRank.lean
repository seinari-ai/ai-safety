import Pure.UniversalPrior.HiddenGraph

/-! A set reached from every vertex needs one representative per bottom
class. Upon adding edges its minimum size cannot rise, and must fall if
a formerly closed vertex acquires an irreversible exit. -/
namespace UniversalPrior.Hidden
open Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c d : Chain S)

def Covers (F : Finset S) := ∀ s, ∃ t ∈ F, Reach c s t

private theorem cover_exists : ∃ k, ∃ F : Finset S, Covers c F ∧ F.card = k :=
  ⟨_,univ,fun s => ⟨s,mem_univ _,[],by simp⟩,rfl⟩

noncomputable def sinks := Nat.find (cover_exists c)

theorem sinks_spec : ∃ F : Finset S, Covers c F ∧ F.card = sinks c := Nat.find_spec (cover_exists c)

theorem sinks_le {F : Finset S} (h : Covers c F) : sinks c ≤ F.card :=
  Nat.find_min' (cover_exists c) ⟨_,h,rfl⟩

theorem sinks_bounds : 0 < sinks c ∧ sinks c ≤ Fintype.card S := by
  obtain ⟨F,hF,e⟩ := sinks_spec c
  have ne : (univ : Finset S).Nonempty := by
    by_contra empty
    have := c.init_sum
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at this
    norm_num at this
  obtain ⟨s,_⟩ := ne
  obtain ⟨t,ht,_⟩ := hF s
  rw [← e]; exact ⟨card_pos.mpr ⟨t,ht⟩,card_le_univ _⟩

variable (he : ∀ s b t, 0 < c.step s b t → 0 < d.step s b t)
include he

theorem sinks_anti : sinks d ≤ sinks c := by
  obtain ⟨F,hF,e⟩ := sinks_spec c
  rw [← e]; apply sinks_le
  intro s; obtain ⟨t,ht,g⟩ := hF s
  exact ⟨t,ht,mono_reach c d he g⟩

theorem closed_of_equal (e : sinks c = sinks d) {s : S} (h : Closed c s) : Closed d s := by
  obtain ⟨F,hF,hcard⟩ := sinks_spec c
  obtain ⟨t,ht,st⟩ := hF s
  intro u su
  by_contra bad
  obtain ⟨v,hv,uv⟩ := hF u
  have ne : v ≠ t := by
    rintro rfl
    exact bad (onward d (mono_reach c d he uv) (mono_reach c d he (h _ st)))
  have cov : Covers d (F.erase t) := by
    intro w; obtain ⟨z,hz,wz⟩ := hF w
    by_cases eq : z = t
    · subst z
      exact ⟨v,mem_erase.mpr ⟨ne,hv⟩,onward d (mono_reach c d he (onward c wz (h _ st)))
        (onward d su (mono_reach c d he uv))⟩
    · exact ⟨z,mem_erase.mpr ⟨eq,hz⟩,mono_reach c d he wz⟩
  have lb := sinks_le d cov
  rw [card_erase_of_mem ht] at lb
  have := (sinks_bounds c).1
  omega

omit he in
noncomputable def rating := 2 * (Fintype.card S - sinks c) + if Branch c then 1 else 0

omit he in
theorem rating_le : rating c ≤ 2 * Fintype.card S - 1 := by
  have := sinks_bounds c; unfold rating; split <;> omega

theorem rating_mono (hi : ∀ t, 0 < c.initial t → 0 < d.initial t) : rating c ≤ rating d := by
  have h := sinks_anti c d he
  have hb := sinks_bounds c
  have eq : sinks c = sinks d → Branch c → Branch d := by
    rintro e ⟨s,a,b,t⟩
    exact ⟨s,mono_access c d hi he a,closed_of_equal c d he e b,mono_split c d he t⟩
  by_cases e : sinks c = sinks d
  · specialize eq e; unfold rating; split <;> split <;> first | omega | contradiction | exact absurd (eq (by assumption)) (by assumption)
  · unfold rating; split <;> split <;> omega

#print axioms rating_mono
#print axioms rating_le
end UniversalPrior.Hidden
