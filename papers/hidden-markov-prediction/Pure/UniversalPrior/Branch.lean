import Pure.UniversalPrior.Binary

/-! A chain of permanent prefixes determines an infinite binary history. -/
namespace UniversalPrior

theorem history_of_chain (x : ℕ → Word) (h : ∀ n, x n <+: x (n+1))
    (hg : ∀ n, n ≤ (x n).length) : ∃ α, ∀ n, pref α (x n).length = x n := by
  have chain {m n : ℕ} (hm : m ≤ n) : x m <+: x n := by
    induction n, hm using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => exact ih.trans (h n)
  have covered (i : ℕ) : i < (x (i+1)).length := hg _
  let α (i : ℕ) := (x (i+1))[i]'(covered i)
  refine ⟨α,fun n => ?_⟩
  unfold pref
  apply List.ext_getElem
  · exact List.length_ofFn
  intro i _ hi
  rw [List.getElem_ofFn]
  rcases le_total (i+1) n with h|h
  · exact (chain h).getElem (covered i)
  · exact ((chain h).getElem hi).symm

theorem branch (k : ℕ) (hk : 0 < k) (P : Word → Prop) (root : P [])
    (step : ∀ x, P x → ∃ a < 2^k, P (x ++ bits k a)) :
    ∃ α : ℕ → Bool, ∀ n, P (pref α (n*k)) := by
  let child (x : Subtype P) : Subtype P :=
    ⟨x.val ++ bits k (step x.val x.property).choose, (step x.val x.property).choose_spec.2⟩
  let s (n : ℕ) := child^[n] ⟨[], root⟩
  have hs (n : ℕ) : s (n+1) = child (s n) := Function.iterate_succ_apply' _ _ _
  have len (n : ℕ) : (s n).val.length = n*k := by
    induction n with
    | zero => exact (Nat.zero_mul k).symm
    | succ n ih => rw [hs]; simp [child, ih, Nat.succ_mul]
  obtain ⟨α,hα⟩ := history_of_chain (fun n => (s n).val)
    (fun n => by rw [hs]; exact ⟨_,rfl⟩)
    (fun n => (Nat.le_mul_of_pos_right n hk).trans_eq (len n).symm)
  exact ⟨α,fun n => by rw [← len n,hα]; exact (s n).property⟩

end UniversalPrior
