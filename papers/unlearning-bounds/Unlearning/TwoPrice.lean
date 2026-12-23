import Unlearning.Frontier

/-! Finite two-price minimax theorem. Merely bounding the number of distinct
transcripts at fixed release and at fixed (release, utility) suffices for the
converse. Matching codes have two independent encoders, one per task. -/
noncomputable section
namespace Unlearning
open Module LinearMap Finset Function
open scoped Classical

variable {X A B Y Z T : Type*}

/-- Compress two statistics in sequence. We may design the second code on the
states that the first code gets right; at execution the encoders do not interact. -/
theorem pack_pair {C D : Type*} [Fintype C] [Fintype D] {s : Finset X} (hs : s.Nonempty)
    (H : X → Y) (U : X → B) (u : B → A) (v : Y → T) (dec : A → T → Y)
    (ok : ∀ x, dec (u (U x)) (v (H x)) = H x) {r w : ℕ} (hr : 0 < r) (hw : 0 < w)
    (ha : width (u ∘ U) s ≤ r * Fintype.card C) (ht : width (v ∘ H) s ≤ w * Fintype.card D) :
    ∃ (f : B → C) (g : Y → D) (read : C × D → Y),
      s.card ≤ wins H s (fun x => (f (U x), g (H x))) read * (r * w) := by
  obtain ⟨i, a, hi⟩ := pack hs _ hr ha
  let S := s.filter fun x => a (i (u (U x))) = u (U x)
  change s.card ≤ S.card * r at hi
  have hs' : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, zero_mul] at hi
    exact hs.card_pos.not_ge hi
  have ht' : width (v ∘ H) S ≤ w * Fintype.card D :=
    (card_le_card (image_mono _ (filter_subset _ _))).trans ht
  obtain ⟨j, b, hj⟩ := pack hs' _ hw ht'
  let read (z : C × D) := dec (a z.1) (b z.2)
  refine ⟨i ∘ u, j ∘ v, read, ?_⟩
  rw [mul_comm r w, ← mul_assoc]
  refine hi.trans (Nat.mul_le_mul_right r (hj.trans (Nat.mul_le_mul_right w (card_le_card ?_))))
  intro x hx
  obtain ⟨hxs, hv⟩ := mem_filter.mp hx
  obtain ⟨h, hu⟩ := mem_filter.mp hxs
  refine mem_filter.mpr ⟨h, ?_⟩
  change b (j (v (H x))) = v (H x) at hv
  change dec (a (i (u (U x)))) (b (j (v (H x)))) = H x
  rw [hu, hv, ok]

/-- Sum a conditional success inequality over utility values. -/
theorem sum_conditional [Fintype X] (R : X → Z) (U : X → B) (H : X → Y)
    (send : X → T) (read : T → Y) (x : X) (p : ℕ)
    (bound : ∀ y ∈ cell R x, wins H (cell (fun z => (R z, U z)) y) send read * p ≤
      (cell (fun z => (R z, U z)) y).card) :
    wins H (cell R x) send read * p ≤ (cell R x).card := by
  let S := cell R x
  let good (z : X) := read (send z) = H z
  have h₁ : ∀ z ∈ S, U z ∈ S.image U := fun _ hz => mem_image_of_mem U hz
  have h₂ : ∀ z ∈ S.filter good, U z ∈ S.image U := fun _ hz => h₁ _ (mem_filter.mp hz).1
  change (S.filter good).card * p ≤ S.card
  rw [card_eq_sum_card_fiberwise (f := U) (t := S.image U) (s := S.filter good) h₂,
    card_eq_sum_card_fiberwise (f := U) (t := S.image U) (s := S) h₁, sum_mul]
  apply sum_le_sum
  intro u hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  have e : (S.filter fun z => U z = U y) = cell (fun z => (R z, U z)) y := by
    ext z
    simp [S, mem_cell.mp hy]
  rw [filter_comm, e]
  exact bound y hy

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] [FiniteDimensional K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup B] [Module K B]

/-- Remaining exponent for the least recoverable release. -/
def excess (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e n m : ℕ) : ℕ :=
  max (frontier H U e - n) (defect H U - m)

/-- Fixed, public choice of the two message lengths. -/
def cheap (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e n : ℕ) := min (min (overlap H U) e) n

def paid (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e n m : ℕ) :=
  min (defect H U) (min m (n - cheap H U e n))

omit [Fintype K] [Fintype V] in
theorem allocation (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e n m : ℕ) :
    cheap H U e n + paid H U e n m ≤ n ∧ paid H U e n m ≤ m ∧
    min (overlap H U) e - cheap H U e n + (defect H U - paid H U e n m) = excess H U e n m := by
  have h := defect_le H U
  unfold excess frontier paid cheap overlap
  omega

omit [AddCommGroup B] in
private theorem width_comp (f : A → B) (g : X → A) (s : Finset X) :
    width (f ∘ g) s ≤ width g s := by
  unfold width
  rw [← image_image]
  exact card_image_le

private theorem width_code {X' : Type*} {a b c : ℕ} (s : Finset X') (f : X' → Fin a → K)
    (hc : width f s ≤ Fintype.card K ^ c) :
    width f s ≤ Fintype.card K ^ (c - b) * Fintype.card (Fin b → K) := by
  rw [Fintype.card_fun, Fintype.card_fin, ← pow_add]
  exact hc.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))

/-- For arbitrary deterministic releases the two noninteractive
messages suffice for the minimax success probability in every public cell. -/
theorem two_price_achievable (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (R : V → Z) {e : ℕ}
    (hu : ∀ x, width U (cell R x) ≤ Fintype.card K ^ e) (n m : ℕ) :
    let C := Fin (cheap H U e n) → K
    let D := Fin (paid H U e n m) → K
    ∃ policy : Z → ((B → C) × (Y → D) × (C × D → Y)), ∀ x,
      let p := policy (R x)
      (cell R x).card ≤ wins H (cell R x) (fun z => (p.1 (U z), p.2.1 (H z))) p.2.2 *
        Fintype.card K ^ excess H U e n m := by
  let C := Fin (cheap H U e n) → K
  let D := Fin (paid H U e n m) → K
  obtain ⟨j, hj, L, M, read, ok⟩ := mixed_banks H (0 : Module.End K V) U
  have hz : defect H (0 : Module.End K V) = finrank K H.range := by
    rw [defect, ker_zero, Submodule.map_top]
  have hk : defect H ((0 : Module.End K V).prod U) = defect H U := by
    rw [defect, ker_prod, ker_zero, top_inf_eq]; rfl
  have hj' : j = overlap H U := by unfold overlap; omega
  apply public_choice (B := (B → C) × (Y → D) × (C × D → Y)) R
    (fun s p => s.card ≤ wins H s (fun z => (p.1 (U z), p.2.1 (H z))) p.2.2 *
      Fintype.card K ^ excess H U e n m)
  intro x
  have hL : width (L ∘ U) (cell R x) ≤ Fintype.card K ^ min (overlap H U) e := by
    rcases le_total (overlap H U) e with h | h
    · rw [min_eq_left h, ← hj']
      simpa [Fintype.card_fun] using width_card (L ∘ U) (cell R x)
    · rw [min_eq_right h]
      exact (width_comp _ _ _).trans (hu x)
  have hM : width (M ∘ H) (cell R x) ≤ Fintype.card K ^ defect H U := by
    simpa [Fintype.card_fun, hk] using width_card (M ∘ H) (cell R x)
  have ok' : ∀ x, read 0 (L (U x)) (M (H x)) = H x := fun x => by simpa using ok x
  obtain ⟨f, g, d, bound⟩ := pack_pair (C := C) (D := D) (cell_nonempty R x) H U L M (read 0)
    ok' (Nat.pow_pos Fintype.card_pos) (Nat.pow_pos Fintype.card_pos)
    (width_code _ _ hL) (width_code _ _ hM)
  rw [← pow_add, (allocation H U e n m).2.2] at bound
  exact ⟨(f, g, d), bound⟩

/-- A single linear projection meets the two-price upper bound simultaneously
for every `n,m` and every cell. The transcript itself can be an arbitrary map
whose support has size ≤ `q^n` overall and ≤ `q^m` after fixing utility. -/
theorem two_price_converse (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e : ℕ) :
    ∃ P : Module.End K V, IsIdempotentElem P ∧
      (∀ x, width U (cell P x) ≤ Fintype.card K ^ e) ∧
      ∀ (n m : ℕ) (x : V) {T : Type*} (send : V → T) (read : T → Y),
        width send (cell P x) ≤ Fintype.card K ^ n →
        (∀ y ∈ cell P x, width send (cell (P.prod U) y) ≤ Fintype.card K ^ m) →
        wins H (cell P x) send read * Fintype.card K ^ excess H U e n m ≤ (cell P x).card := by
  obtain ⟨P, hi, hk, hu, hp⟩ := projection_attains H U e
  refine ⟨P, hi, fun x => ?_, ?_⟩
  · rw [width_linear]
    exact Nat.pow_le_pow_right Fintype.card_pos (hu.trans_le (min_le_right _ _))
  intro n m x T send read hn hm
  have eq : defect H (P.prod U) = defect H U := by
    rw [defect, ker_prod, inf_eq_right.mpr hk]; rfl
  unfold excess
  rcases le_total (frontier H U e - n) (defect H U - m) with h | h
  · rw [max_eq_right h, ← eq]
    apply sum_conditional P U
    exact fun y hy => support_converse H (P.prod U) y m send read (hm y hy)
  · rw [max_eq_left h, ← hp]
    exact support_converse H P x n send read hn


private theorem width_congr {f g : X → A} {s : Finset X} (h : ∀ x ∈ s, f x = g x) :
    width f s = width g s := congrArg Finset.card (Finset.image_congr h)

omit [AddCommGroup V] [AddCommGroup B] in
/-- An encoder pair fits both prices. Conditioning on utility fixes the first
component, so the second component determines the entire transcript. -/
theorem pair_budget {C D : Type*} [Fintype C] [Fintype D]
    (R : V → Z) (U : V → B) (x : V) (f : B → C) (g : V → D) :
    let send := fun z => (f (U z), g z)
    width send (cell R x) ≤ Fintype.card C * Fintype.card D ∧
    width send (cell (fun z => (R z, U z)) x) ≤ Fintype.card D := by
  dsimp only
  constructor
  · rw [← Fintype.card_prod]; apply width_card
  · let s := cell (fun z => (R z, U z)) x
    have h : width (fun z => (f (U z), g z)) s = width ((Prod.mk (f (U x))) ∘ g) s := by
      apply width_congr
      intro z hz
      rw [show U z = U x from congrArg Prod.snd (mem_cell.mp hz)]
      rfl
    rw [h]
    exact (width_comp _ _ _).trans (width_card g _)

/-- Attainment as an integer equality in every cell, for the projection from
`two_price_converse`. The public policy is chosen before the hidden state. -/
theorem two_price_minimax (H : V →ₗ[K] Y) (U : V →ₗ[K] B) (e : ℕ) :
    ∃ P : Module.End K V, IsIdempotentElem P ∧ (∀ x, width U (cell P x) ≤ Fintype.card K ^ e) ∧
      ∀ n m : ℕ,
      (∀ (x : V) (send : V → Fin n → K) (read : (Fin n → K) → Y),
        (∀ y ∈ cell P x, width send (cell (P.prod U) y) ≤ Fintype.card K ^ m) →
        wins H (cell P x) send read * Fintype.card K ^ excess H U e n m ≤ (cell P x).card) ∧
      let C := Fin (cheap H U e n) → K
      let D := Fin (paid H U e n m) → K
      ∃ policy : V → ((B → C) × (Y → D) × (C × D → Y)), ∀ x,
        let p := policy (P x)
        let send := fun z => (p.1 (U z), p.2.1 (H z))
        width send (cell P x) ≤ Fintype.card K ^ n ∧
        width send (cell (P.prod U) x) ≤ Fintype.card K ^ m ∧
        wins H (cell P x) send p.2.2 * Fintype.card K ^ excess H U e n m = (cell P x).card := by
  obtain ⟨P, hi, hu, bound⟩ := two_price_converse H U e
  refine ⟨P, hi, hu, fun n m => ⟨?_, ?_⟩⟩
  · intro x send read hm
    exact bound n m x send read (by simpa [Fintype.card_fun] using width_card send (cell P x)) hm
  obtain ⟨policy, attain⟩ := two_price_achievable H U P hu n m
  refine ⟨policy, fun x => ?_⟩
  let p := policy (P x)
  let send := fun z => (p.1 (U z), p.2.1 (H z))
  have fit : ∀ y, width send (cell P y) ≤ Fintype.card K ^ n ∧
      width send (cell (P.prod U) y) ≤ Fintype.card K ^ m := by
    intro y
    have hb := pair_budget P U y p.1 (p.2.1 ∘ H)
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_add] at hb
    exact ⟨hb.1.trans (Nat.pow_le_pow_right Fintype.card_pos (allocation H U e n m).1),
      hb.2.trans (Nat.pow_le_pow_right Fintype.card_pos (allocation H U e n m).2.1)⟩
  exact ⟨(fit x).1, (fit x).2,
    le_antisymm (bound n m x send p.2.2 (fit x).1 (fun y _ => (fit y).2)) (attain x)⟩

end Unlearning
