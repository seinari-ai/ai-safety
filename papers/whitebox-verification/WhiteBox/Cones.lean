import WhiteBox.Certify

/-! Exact detection for a one-sided polyhedral clean-code fiber. Its lineality
costs one reading per dimension. The entire pointed part costs one extra scalar,
shared between all supports. -/

namespace WhiteBox
open Module
noncomputable section

variable {E A Y C T : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
  {p q : ℕ} {P : A → E →ₗ[ℝ] Y}

/-- The clean path characterizes deterministic auditing without geometric hypotheses. -/
theorem clean_path (obs : E → C) (bad : E → Prop) :
    CanAudit P obs bad Unit p q 0 0 ↔
    ∃ (S : Finset A) (a : Fin q → Row E), S.card ≤ p ∧ ∀ x, bad x → obs x = obs 0 →
      (∀ i ∈ S, P i x = 0) → (∀ j, a j x = 0) → False := by
  classical
  rw [one_seed]
  constructor
  · rintro ⟨d,hd,hb⟩
    obtain ⟨S,a,hs,ht⟩ := Tree.trace P (d (obs 0))
    refine ⟨S,a,hs,fun x hx ho hp ha => ?_⟩
    have hf := hb x hx
    rw [ho,ht x hp ha,hd] at hf
    contradiction
  · rintro ⟨S,a,hs,kill⟩
    obtain ⟨d,hd⟩ := Tree.compile P S hs a
    refine ⟨fun c => if c = obs 0 then d else .done false, by simp [hd],fun x hx => ?_⟩
    dsimp only
    split
    · rename_i he
      exact Bool.eq_false_iff.mpr fun h => kill _ hx he ((hd _).mp h).1 ((hd _).mp h).2
    · rfl

/-- A cone with a linear score nonpositive on every direction. Its score-zero
slice must be exactly a subspace, and translating any ray by that subspace
preserves membership. These facts will be derived from individual encoder rows. -/
structure Wedge (E : Type) [AddCommGroup E] [Module ℝ E] where
  ray : E → Prop
  flat : Submodule ℝ E
  score : Row E
  contains : ∀ x ∈ flat, ray x
  translate : ∀ x, ray x → ∀ y ∈ flat, ray (x+y)
  nonpos : ∀ x, ray x → score x ≤ 0
  vanishes : ∀ x, ray x → score x = 0 → x ∈ flat

namespace Wedge
variable (K : Wedge E)

def Extra : Prop := ∃ x, K.ray x ∧ x ∉ K.flat

def toll : ℕ := by classical exact if K.Extra then 1 else 0

/-- If a reading array detects the entire cone, it detects its flat, and
saturating rank on the flat would let it cancel any remaining ray. -/
theorem cost [FiniteDimensional ℝ E] (a : Fin q → Row E)
    (kill : ∀ x, K.ray x → (∀ j, a j x = 0) → x = 0) :
    finrank ℝ K.flat + K.toll ≤ q := by
  classical
  let L : K.flat →ₗ[ℝ] Vec (Fin q) := LinearMap.pi fun j => (a j).domRestrict K.flat
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x h => Subtype.ext (kill x (K.contains x x.property) fun j => congrFun h j)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at hh
  unfold toll
  split
  · rename_i he
    suffices finrank ℝ K.flat ≠ q by omega
    intro hq
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_pi,Fintype.card_fin,hq])).mp hi
    obtain ⟨x,hx,hne⟩ := he
    obtain ⟨y,hy⟩ := hs (fun j => -a j x)
    have hz : x + y.val = 0 := by
      apply kill _ (K.translate x hx y y.property)
      intro j
      rw [map_add,show a j y.val = -a j x from congrFun hy j,add_neg_cancel]
    exact hne ((eq_neg_of_add_eq_zero_left hz).symm ▸ K.flat.neg_mem y.property)
  · omega

variable {U : Type} [Finite U] [FiniteDimensional ℝ E]

/-- All cones share the same score. One extra slot therefore suffices even
when a different support could be responsible for each observation. -/
theorem family_cost (W : U → Wedge E) (score : Row E) (hs : ∀ t, (W t).score = score)
    (e : ℕ) (he : e = 0 ∨ e = 1) (hflat : ∀ t, (W t).Extra → e = 1)
    (hq : ∀ t, finrank ℝ (W t).flat + e ≤ q) (eq : e ≤ q) :
    ∃ a : Fin q → Row E, ∀ t x, (W t).ray x → (∀ i, a i x = 0) → x = 0 := by
  classical
  have design (n : ℕ) (hn : ∀ t, finrank ℝ (W t).flat ≤ n) :
      ∃ a : Fin n → Row E, ∀ t x, x ∈ (W t).flat → (∀ i, a i x = 0) → x = 0 := by
    simpa using (simultaneous_iff (fun _ : U => (Finset.univ : Finset (Fin n)))
      (fun t => (W t).flat)).mpr (by simpa using hn)
  rcases he with rfl|rfl
  · obtain ⟨a,ha⟩ := design q (by simpa using hq)
    refine ⟨a,fun t x hx h => ha t x ?_ h⟩
    by_contra hn
    exact Nat.zero_ne_one (hflat t ⟨x,hx,hn⟩)
  · cases q with
    | zero => omega
    | succ n =>
      obtain ⟨a,ha⟩ := design n (fun t => Nat.le_of_succ_le_succ (hq t))
      refine ⟨Fin.cons score a,fun t x hx hz => ?_⟩
      rw [Fin.forall_fin_succ] at hz
      simp only [Fin.cons_zero,Fin.cons_succ] at hz
      exact ha t x ((W t).vanishes x hx (by rw [hs]; exact hz.1)) hz.2

end Wedge

variable {B : Type} [Fintype B] [FiniteDimensional ℝ E] {s : ℕ}

def Wedge.onBlocks (K : Wedge E) (t : Finset B) : Wedge (B → E) where
  ray X := (∀ i, K.ray (X i)) ∧ ∀ i ∉ t, X i = 0
  flat := blocks (fun _ => K.flat) t
  score := ∑ i : B, K.score.comp (localPatch E i)
  contains X hx := ⟨fun i => K.contains _ (hx.1 i),hx.2⟩
  translate X hx Y hy := ⟨fun i => K.translate _ (hx.1 i) _ (hy.1 i),
    fun i hi => by simp [hx.2 i hi,hy.2 i hi]⟩
  nonpos X hx := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonpos fun i _ => K.nonpos _ (hx.1 i)
  vanishes X hx hz := by
    rw [LinearMap.sum_apply] at hz
    have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => K.nonpos _ (hx.1 i))).mp
      (show ∑ i, K.score (X i) = 0 from hz)
    exact ⟨fun i => K.vanishes _ (hx.1 i) (he i (Finset.mem_univ _)),hx.2⟩

namespace Wedge
variable (K : Wedge E)

omit [FiniteDimensional ℝ E] in
theorem onBlocks_extra (t : Finset B) : (K.onBlocks t).Extra ↔ t.Nonempty ∧ K.Extra := by
  classical
  constructor
  · rintro ⟨X,hx,hn⟩
    have he : ∃ i, X i ∉ K.flat := by
      by_contra! h
      exact hn ⟨h,hx.2⟩
    obtain ⟨i,hi⟩ := he
    have hit : i ∈ t := by
      by_contra h
      exact hi (by rw [hx.2 i h]; exact K.flat.zero_mem)
    exact ⟨⟨i,hit⟩,X i,hx.1 i,hi⟩
  · rintro ⟨⟨i,hi⟩,x,hx,hn⟩
    refine ⟨Pi.single i x,⟨fun j => ?_,fun j hj => ?_⟩, fun h => hn ?_⟩
    · by_cases he : j = i
      · simpa [he] using hx
      · rw [Pi.single_eq_of_ne he]; exact K.contains _ K.flat.zero_mem
    · exact Pi.single_eq_of_ne (show j ≠ i from fun he => hj (he ▸ hi)) _
    · simpa using h.1 i

/-- Cost on `n` possible surviving cells. -/
def price (n : ℕ) := n * finrank ℝ K.flat + if n = 0 then 0 else K.toll

theorem price_eq (t : Finset B) :
    finrank ℝ (K.onBlocks t).flat + (K.onBlocks t).toll = K.price t.card := by
  classical
  change finrank ℝ (blocks (fun _ => K.flat) t) + _ = _
  rw [blocks_rank,price,toll,toll,onBlocks_extra]
  by_cases h : t.Nonempty
  · simp [h,Finset.card_pos.mpr h |>.ne']
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

omit [FiniteDimensional ℝ E] in
theorem price_mono {i j : ℕ} (h : i ≤ j) : K.price i ≤ K.price j := by
  have := Nat.mul_le_mul_right (finrank ℝ K.flat) h
  unfold price
  split_ifs <;> omega

/-- With local patches the largest surviving support determines the exact cost. -/
theorem local_cost {obs : (B → E) → C} {bad : (B → E) → Prop}
    (cover : ∀ x, bad x → obs x = obs 0 → x ≠ 0 ∧ Sparse s x ∧ ∀ i, K.ray (x i))
    (realize : ∀ x, x ≠ 0 → Sparse s x → (∀ i, K.ray (x i)) →
      ∃ r : ℝ, bad (r • x) ∧ obs (r • x) = obs 0) :
    CanAudit (localPatch E) obs bad Unit p q 0 0 ↔ K.price (min s (Fintype.card B - p)) ≤ q := by
  classical
  rw [clean_path]
  constructor
  · rintro ⟨S,a,hs,ha⟩
    let free := Finset.univ \ S
    have hf : free.card = Fintype.card B - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (min_le_right s free.card)
    have hl := K.price_mono (min_le_min_left s (Nat.sub_le_sub_left hs (Fintype.card B)))
    rw [← hf,← htc,← K.price_eq t] at hl
    refine hl.trans ((K.onBlocks t).cost a ?_)
    intro x hx hz
    by_contra hn
    obtain ⟨r,hb,ho⟩ := realize x hn ⟨⟨t,htc.trans_le (min_le_left ..)⟩,hx.2⟩ hx.1
    refine ha _ hb ho (fun i hi => ?_) (fun j => by rw [map_smul,hz,smul_zero])
    rw [map_smul,localPatch_apply,hx.2 i (fun hh => (Finset.mem_sdiff.mp (ht hh)).2 hi),smul_zero]
  · intro hq
    obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (min_le_right p (Finset.univ : Finset B).card)
    rw [Finset.card_univ] at hs
    let n := min s (Fintype.card B - p)
    let W (t : Small B s) := K.onBlocks (t.val \ S)
    let e := if n = 0 then 0 else K.toll
    have hc (t : Small B s) : (t.val \ S).card ≤ n := by
      refine le_min (Finset.card_le_card Finset.sdiff_subset |>.trans t.property) ?_
      have hl := Finset.card_le_card (show t.val \ S ⊆ Finset.univ \ S from
        fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hs] at hl
      omega
    have he : e = 0 ∨ e = 1 := by unfold e toll; split_ifs <;> simp
    have hflat (t : Small B s) (h : (W t).Extra) : e = 1 := by
      obtain ⟨hn,hk⟩ := (K.onBlocks_extra _).mp h
      have hp := (Finset.card_pos.mpr hn).trans_le (hc t)
      simp [e,hp.ne',toll,hk]
    change n * finrank ℝ K.flat + e ≤ q at hq
    have hd (t : Small B s) : finrank ℝ (W t).flat + e ≤ q := by
      change finrank ℝ (blocks (fun _ => K.flat) (t.val \ S)) + e ≤ q
      rw [blocks_rank]
      simpa using (Nat.add_le_add_right (Nat.mul_le_mul_right (finrank ℝ K.flat) (hc t)) e).trans hq
    obtain ⟨a,ha⟩ := family_cost W (∑ i : B, K.score.comp (localPatch E i))
      (fun _ => rfl) e he hflat hd (by omega)
    refine ⟨S,a,hs.trans_le (min_le_left ..),fun x hx ho hp hz => ?_⟩
    obtain ⟨hn,⟨t,ht⟩,hr⟩ := cover x hx ho
    apply hn
    refine ha t x ⟨hr,fun i hi => ?_⟩ hz
    by_cases h : i ∈ S
    · exact hp i h
    · exact ht i (fun hh => hi (Finset.mem_sdiff.mpr ⟨hh,h⟩))

end Wedge
end
end WhiteBox
