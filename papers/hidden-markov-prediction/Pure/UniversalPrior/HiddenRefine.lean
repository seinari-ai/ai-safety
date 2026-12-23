import Pure.UniversalPrior.HiddenPredictive

/-! Choose one positive deterministic exit at each vertex. Prefix classes
of these reference outputs refine at most n−1 times. An edge violating
the reference therefore yields differing words of length at most n. -/
namespace UniversalPrior.Hidden
open Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

def Short (s : S) (k : ℕ) := ∃ x y : Word, x.length ≤ k ∧ x.length = y.length ∧ x ≠ y ∧
  0 < future c s x ∧ 0 < future c s y

section Reference
variable (b : S → Bool) (f : S → S)
private def ref (s : S) : ℕ → Word
  | 0 => []
  | k+1 => b s :: ref (f s) k

omit [Fintype S] [Primcodable S] in
private theorem ref_len (s : S) (k) : (ref b f s k).length = k := by
  induction k generalizing s <;> simp_all [ref]

omit [Fintype S] [Primcodable S] in
private theorem ref_take (s : S) (k) : (ref b f s (k+1)).take k = ref b f s k := by
  induction k generalizing s with
  | zero => simp [ref]
  | succ k ih => rw [ref,List.take_succ_cons,ih,ref]

omit [Primcodable S] in
private theorem stable (s : S) : ∃ k < Fintype.card S,
    ∀ t u, ref b f t k = ref b f u k → ∀ m, ref b f t m = ref b f u m := by
  let U (k : ℕ) := univ.image (fun t => ref b f t k)
  have count : ∃ k < Fintype.card S, (U (k+1)).card ≤ (U k).card := by
    by_contra! h
    have grow (k) (hk : k ≤ Fintype.card S) : k+1 ≤ (U k).card := by
      induction k with
      | zero => exact card_pos.mpr (image_nonempty.mpr ⟨s,mem_univ _⟩)
      | succ k ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (h k hk))
    have lim : (U (Fintype.card S)).card ≤ Fintype.card S := card_image_le.trans (card_univ.le)
    have := grow _ le_rfl; omega
  obtain ⟨k,hk,le⟩ := count
  have img : (U (k+1)).image (List.take k) = U k := by simp [U,image_image,Function.comp_def,ref_take]
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := U (k+1)) (f := List.take k)) (by rwa [img]))
  have step (t u : S) (eq : ref b f t k = ref b f u k) : b t = b u ∧ ref b f (f t) k = ref b f (f u) k := by
    have e : ref b f t (k+1) = ref b f u (k+1) := inj (mem_image_of_mem _ (mem_univ _))
      (mem_image_of_mem _ (mem_univ _)) (by rw [ref_take,ref_take,eq])
    simpa [ref] using e
  refine ⟨k,hk,fun t u eq m => ?_⟩
  induction m generalizing t u with
  | zero => rfl
  | succ m ih =>
    obtain ⟨h,g⟩ := step _ _ eq
    rw [ref,ref,h,ih _ _ g]
end Reference

theorem short_origin {s : S} (hs : Split c s) : ∃ t, Reach c s t ∧ Short c t (Fintype.card S) := by
  have out (t : S) : ∃ b u, 0 < c.step t b u := by
    by_contra! h
    exact (show (0:ℝ) < 1 by norm_num).not_ge ((c.sum t).symm.le.trans (sum_nonpos fun b _ => sum_nonpos fun u _ => h b u))
  choose b f he using out
  obtain ⟨k,hk,stab⟩ := stable b f s
  have pos (t m) : 0 < future c t (ref b f t m) := by
    induction m generalizing t with
    | zero => simp [ref]
    | succ m ih => rw [ref]; exact push c (he t) (ih _)
  by_contra! bad
  have same (t : S) (ht : Reach c s t) (x : Word) (hx : 0 < future c t x) : x = ref b f t x.length := by
    induction x generalizing t with
    | nil => rfl
    | cons d x ih =>
      obtain ⟨u,hu,htail⟩ := pop c hx
      have eq : d :: ref b f u k = b t :: ref b f (f t) k := by
        by_contra ne
        exact bad t ht ⟨_,_,by rw [List.length_cons,ref_len]; omega,by simp [ref_len],ne,
          push c hu (pos u k),push c (he t) (pos (f t) k)⟩
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      rw [List.length_cons,ref,← stab _ _ e x.length,← ih u (onward c ht ⟨[b t],by simpa using hu⟩) htail]
  have self : Reach c s s := ⟨[],by simp⟩
  obtain ⟨x,y,len,ne,hx,hy⟩ := hs
  exact ne ((same _ self _ hx).trans (by rw [len,← same _ self _ hy]))

#print axioms short_origin
end UniversalPrior.Hidden
