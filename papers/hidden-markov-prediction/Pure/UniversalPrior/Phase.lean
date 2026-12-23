import Pure.UniversalPrior.FiniteState

/-! Equal-length return routes in a finite labelled graph. The relation may
be nondeterministic: several hidden endpoints may share the same word. -/
namespace UniversalPrior.Phase
variable {S : Type} [Finite S] (R : S → Word → S → Prop)
    (self : ∀ s, R s [] s)
    (append : ∀ {s t u x y}, R s x t → R t y u → R s (x++y) u) {s : S}
include self append

omit [Finite S] in
private theorem copies {x : Word} (hp : R s x s) (n : ℕ) :
    ∃ z : Word, z.length = x.length*n ∧ R s z s := by
  induction n with
  | zero => exact ⟨[],by simp,self _⟩
  | succ n ih =>
    obtain ⟨z,hl,hz⟩ := ih
    exact ⟨z++x,by simp [hl,Nat.mul_succ],append hz hp⟩

/-- Any positive cycle gives a valid period. If a state is reached after
a multiple of that period, one fixed lead suffices to return to the root. -/
theorem aligned (back : ∀ t y, R s y t → ∃ v, R t v s) {p : Word} (hp : R s p s)
    (hD : 0 < p.length) : ∃ B : ℕ, p.length ∣ B ∧
      ∀ t y, R s y t → p.length ∣ y.length → ∃ z : Word, z.length = B ∧ R t z s := by
  let D := p.length
  let A := {t : S // ∃ y, R s y t ∧ D ∣ y.length}
  have choice (t : A) : ∃ z : Word, D ∣ z.length ∧ R t.val z s := by
    obtain ⟨y,hy,hd⟩ := t.property
    obtain ⟨u,hu⟩ := back _ _ hy
    obtain ⟨v,hv,hv'⟩ := copies R self append (append hy hu) (D-1)
    have hl : y.length + (u++v).length = (y++u).length * D := by
      rw [List.length_append,hv,← Nat.add_assoc,← List.length_append,add_comm,← Nat.mul_succ,
        show (D-1).succ = D by unfold D; omega]
    exact ⟨u++v,(Nat.dvd_add_iff_right hd).mpr (hl ▸ dvd_mul_left D (y++u).length),append hu hv'⟩
  choose z hz using choice
  obtain ⟨M,hM⟩ := Finite.exists_le fun t => (z t).length
  let B := D*M
  have hb : D ∣ B := dvd_mul_right _ _
  refine ⟨B,hb,fun t y hy hd => ?_⟩
  let a : A := ⟨t,y,hy,hd⟩
  obtain ⟨hd',ht⟩ := hz a
  obtain ⟨n,hn⟩ := Nat.dvd_sub hb hd'
  obtain ⟨v,hv,hv'⟩ := copies R self append hp n
  have le : (z a).length ≤ B := (hM a).trans (Nat.le_mul_of_pos_left _ hD)
  have hm : v.length = D*n := hv
  exact ⟨z a++v,by rw [List.length_append]; omega,append ht hv'⟩
end UniversalPrior.Phase
