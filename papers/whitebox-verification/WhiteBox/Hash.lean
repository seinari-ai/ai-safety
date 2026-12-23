import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-! Perfect hashing after arbitrary seed erasures. Count assignments by storing
one extra color in every row where two members of the support collide. -/

namespace WhiteBox.Robust
open Function

variable {B : Type} {s L h q t : ℕ}

private abbrev Table (B : Type) (L t q : ℕ) := Fin L → Fin t → B → Fin q
private abbrev Coalition (L h : ℕ) := {J : Finset (Fin L) // J.card = h}
private abbrev Pairs (h t s : ℕ) := Fin h → Fin t → Fin s × Fin s

/-- Read the extra color at the first index of the pair, then restore that
entry from the second index. Outside the coalition the table is unchanged. -/
private noncomputable def decode (u : Fin s → B) (J : Coalition L h) (p : Pairs h t s)
    (a : Table B L t q) : Table B L t q × (Fin h → Fin t → Fin q) := by
  classical
  let e := Finset.equivFinOfCardEq J.property
  exact (fun i j => if hi : i ∈ J.val then
           let xy := p (e ⟨i, hi⟩) j
           update (a i j) (u xy.1) (a i j (u xy.2))
         else a i j,
         fun k j => a (e.symm k).val j (u (p k j).1))

private theorem store (u : Fin s → B) (J : Coalition L h) (p : Pairs h t s)
    (a : Table B L t q) (r : Fin h → Fin t → Fin q)
    (collide : ∀ k j, let i := (Finset.equivFinOfCardEq J.property).symm k
                       let xy := p k j
                       u xy.1 ≠ u xy.2 ∧ a i.val j (u xy.1) = a i.val j (u xy.2)) :
    ∃ b, decode u J p b = (a, r) := by
  classical
  let e := Finset.equivFinOfCardEq J.property
  let b : Table B L t q := fun i j => if hi : i ∈ J.val then
      let k := e ⟨i, hi⟩
      update (a i j) (u (p k j).1) (r k j)
    else a i j
  refine ⟨b, Prod.ext ?_ ?_⟩
  · funext i j
    by_cases hi : i ∈ J.val
    · have hc := collide (e ⟨i, hi⟩) j
      simp only [e, Equiv.symm_apply_apply] at hc
      simp only [decode, b, e, dif_pos hi, update_of_ne hc.1.symm, update_idem,
        ← hc.2, update_eq_self]
    · simp [decode, b, hi]
  · funext k j
    simp [decode, b, e]

/-- Every support of size at most `s` has an injective row among any `h`
seeds. The bad certificates cost one support list, one coalition and one
ordered pair per row; the stored colors contribute `q^(h*t)` possibilities. -/
theorem hash {B : Type} [Fintype B] {s L h q t : ℕ}
    (_hs : 0 < s) (hn : 2 ≤ Fintype.card B) (_hh : 0 < h) (_hl : h ≤ L) (hq : 0 < q)
    (bound : (Fintype.card B)^s * L.choose h * (s*s)^(h*t) < q^(h*t)) :
    ∃ a : Fin L → Fin t → B → Fin q, ∀ T : Finset B, T.card ≤ s →
      ∀ J : Finset (Fin L), J.card = h → ∃ i ∈ J, ∃ j, Set.InjOn (a i j) T := by
  classical
  by_contra! bad
  let A := Table B L t q
  let W := ((Fin s → B) × Coalition L h) × Pairs h t s
  let D := fun z : W × A =>
    let (((u, J), p), b) := z
    decode u J p b
  have surj : Surjective D := by
    rintro ⟨a, r⟩
    obtain ⟨T, hT, J, hJ, fail⟩ := bad a
    -- Pad the support to an s-tuple, allowing repeated entries.
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin s)
      (by simpa using hT)
    obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card B by omega)
    let u := Function.extend v (fun x : T => x.val) (fun _ => b₀)
    have uv (x : T) : u (v x) = x.val := v.injective.extend_apply _ _ _
    let e := Finset.equivFinOfCardEq hJ
    have pairs (k : Fin h) (j : Fin t) : ∃ xy : Fin s × Fin s,
        u xy.1 ≠ u xy.2 ∧ a (e.symm k).val j (u xy.1) = a (e.symm k).val j (u xy.2) := by
      have f := fail _ (e.symm k).property j
      unfold Set.InjOn at f
      push Not at f
      obtain ⟨x, hx, y, hy, he, hne⟩ := f
      refine ⟨(v ⟨x, hx⟩, v ⟨y, hy⟩), ?_⟩
      simpa only [uv] using And.intro hne he
    choose p hp using pairs
    obtain ⟨b, hb⟩ := store u ⟨J, hJ⟩ p a r hp
    exact ⟨(((u, ⟨J, hJ⟩), p), b), hb⟩
  have ha : 0 < Fintype.card A := by
    simp only [A, Table, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (Nat.pow_pos (Nat.pow_pos hq))
  have less : Fintype.card W < Fintype.card (Fin h → Fin t → Fin q) := by
    simpa [W, Coalition, Pairs, Nat.mul_comm h t, Nat.pow_mul] using bound
  have le := Fintype.card_le_of_surjective D surj
  rw [Fintype.card_prod, Fintype.card_prod, Nat.mul_comm (Fintype.card A)] at le
  exact (Nat.mul_lt_mul_of_pos_right less ha).not_ge le

end WhiteBox.Robust
