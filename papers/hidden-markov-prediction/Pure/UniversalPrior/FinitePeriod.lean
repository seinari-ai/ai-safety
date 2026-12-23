import Pure.UniversalPrior.Phase

namespace UniversalPrior.FiniteState
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

def BridgeTo (r : S) (D B : ℕ) := ∀ y, 0 < law c y → D ∣ y.length+B →
  ∃ z : Word, z.length = B ∧ 0 < law c (y++z) ∧ state c (y++z) = r

abbrev Bridge := BridgeTo c c.initial

theorem aligned (hs : Recurrent c) : ∃ D B : ℕ, 0 < D ∧ D ∣ B ∧ Bridge c D B := by
  let R := fun s y t => 0 < law (fromState c s) y ∧ state (fromState c s) y = t
  have app {s t u x y} (hx : R s x t) (hy : R t y u) : R s (x++y) u := by
    unfold R; rw [law_append,state_append,hx.2,from_from]; exact ⟨mul_pos hy.1 hx.1,hy.2⟩
  have back (t y) (hy : R c.initial y t) : ∃ v, R t v c.initial := by
    obtain ⟨v,hv,he⟩ := hs.back y hy.1
    rw [law_append] at hv; rw [state_append] at he
    rw [← hy.2,from_initial]; exact ⟨v,pos_of_mul_pos_left hv hy.1.le,he⟩
  obtain ⟨u,hu⟩ := hs.back [false] (by simpa [law] using hs.split false)
  let p := [false]++u
  have hp : R c.initial p c.initial := hu
  have hD : 0 < p.length := by simp [p]
  obtain ⟨B,hB,hb⟩ := Phase.aligned R (by intro s; simp [R,fromState]) app back hp hD
  refine ⟨p.length,B,hD,hB,fun y hy hd => ?_⟩
  have h : R c.initial y (state c y) := ⟨hy,rfl⟩
  obtain ⟨z,hz,hz'⟩ := hb _ _ h ((Nat.dvd_add_iff_left hB).mpr hd)
  exact ⟨z,hz,app h hz'⟩

theorem period (hs : Recurrent c) : ∃ D B : ℕ, 0 < D ∧ Bridge c D B := by
  obtain ⟨D,B,hD,_,hb⟩ := aligned c hs
  exact ⟨D,B,hD,hb⟩

#print axioms period
end UniversalPrior.FiniteState
