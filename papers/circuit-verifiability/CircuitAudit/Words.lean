import CircuitAudit.Bounded
import CircuitAudit.Dominance

/-! A tiny sub-interface: a scalar returns a ternary sign or one threshold bit.
 A forward trace returns the sign and both bits. Exact rows are used for the converse. -/
namespace CircuitAudit.Keys
open Finset Network
noncomputable section
variable {n p q : ℕ} (J : Finset (Fin n))

def polarity (r : ℝ) : Option Bool := if r = 0 then none else some (decide (0 < r))
def packet (y : ℝ × ℝ × ℝ) := (polarity y.1, decide (y.2.1 ≤ 1), decide (y.2.2 ≤ 1))
abbrev Packet := Option Bool × Bool × Bool
def pick (s : Bool) (y : Packet) := if s then y.2.1 else y.2.2
abbrev Tree (J : Finset (Fin n)) := Gated.Plan (arch J 0 0)

/-- Each constructor factors its continuation through a finite alphabet.
 At a site the selected wire is a unit coordinate by `at_key`. -/
inductive Small : {p q : ℕ} → Tree J p q → Prop where
  | stop {p q : ℕ} (a : Prop) : Small (.stop (p := p) (q := q) a)
  | gate {p q : ℕ} (k : Option Bool → Tree J p q) (h : ∀ y, Small (k y)) :
      Small (.read (LinearMap.fst ..) (fun r => k (polarity r)))
  | bit {p q : ℕ} (s : Bool) (x : Bits n) (hx : x ∈ sites J s)
      (k : Bool → Tree J p q) (h : ∀ y, Small (k y)) :
      Small (.read ((Wire J s x).comp (LinearMap.snd ..)) (fun y => k (decide (y ≤ 1))))
  | pair {p q : ℕ} (x : Bits n) (k : Packet → Tree J p q) (h : ∀ y, Small (k y)) :
      Small (.inspect x (fun y => k (packet y)))

private theorem pick_eq (z : Gated.File (arch J 0 0)) (s : Bool) (x : Bits n) :
    pick s (packet (Gated.trace z x)) = decide (Wire J s x z.2 ≤ 1) := by
  rw [trace_wire]; cases s <;> rfl

private theorem scan_bits (s : Bool) (T : Finset (Bits n)) (sub : T ⊆ sites J s) (fit : T.card ≤ p+q) :
    ∃ V : Tree J p q, Small J V ∧ ∀ z, V.run z ↔ ∀ x ∈ T, Wire J s x z.2 ≤ 1 := by
  induction T using Finset.induction_on generalizing p q with
  | empty => exact ⟨.stop True,.stop _,fun _ => by simp [Gated.Plan.run]⟩
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at fit
    obtain ⟨hs,ht⟩ := insert_subset_iff.mp sub
    cases q with
    | succ q =>
      obtain ⟨V,hv,ok⟩ := ih (p := p) (q := q) ht (by omega)
      let k := fun b : Bool => if b then V else Gated.Plan.stop False
      refine ⟨_,.bit s x hs k (fun b => by unfold k; split; exact hv; exact .stop _),fun z => ?_⟩
      rw [Gated.Plan.run]
      change (k (decide (Wire J s x z.2 ≤ 1))).run z ↔ _
      by_cases e : Wire J s x z.2 ≤ 1 <;> simp [k,e,ok,Gated.Plan.run]
    | zero =>
      cases p with
      | zero => omega
      | succ p =>
        obtain ⟨V,hv,ok⟩ := ih (p := p) (q := 0) ht (by omega)
        let k := fun y : Packet => if pick s y then V else Gated.Plan.stop False
        refine ⟨_,.pair x k (fun b => by unfold k; split; exact hv; exact .stop _),fun z => ?_⟩
        rw [Gated.Plan.run]
        by_cases e : Wire J s x z.2 ≤ 1 <;> simp [k,pick_eq,e,ok,Gated.Plan.run]

private theorem safe_bits (z : Gated.File (arch J 0 0)) {s : Bool} (e : polarity z.1 = some s) :
    (family J 0 0).Safe z ↔ ∀ x ∈ sites J s, Wire J s x z.2 ≤ 1 := by
  obtain ⟨r,w⟩ := z
  have live : 0 < Gated.signed s r := by
    change polarity r = _ at e
    unfold polarity at e
    split at e
    · contradiction
    next ne =>
      obtain rfl := Option.some.inj e
      rcases lt_or_gt_of_ne ne with h|h <;> simp [Gated.signed,h,not_lt.mpr h.le]
  rw [(family J 0 0).safe_iff live]
  constructor
  · intro h x _
    exact sub_nonpos.mp ((le_max_left _ _).trans (h x).le)
  · intro h x
    apply max_eq_right
    apply sub_nonpos.mpr
    by_cases hx : x ∈ sites J s
    · exact h x hx
    rw [zero_off J 0 0 s w hx]; exact zero_le_one

private theorem sleeping (z : Gated.File (arch J 0 0)) (e : polarity z.1 = none) :
    (family J 0 0).Safe z := by
  have hz : z.1 = 0 := by simpa [polarity] using e
  simpa only [← hz] using (family J 0 0).off z.2

private theorem gate_scan (fit : n ≤ p+q) :
    ∃ V : Tree J p (q+1), Small J V ∧ ∀ z, V.run z ↔ (family J 0 0).Safe z := by
  have step (s : Bool) := scan_bits J (p := p) (q := q) s (sites J s) (Subset.refl _) (by simpa)
  let k := fun a : Option Bool => a.elim (Gated.Plan.stop True) (fun s => (step s).choose)
  have hk : ∀ a, Small J (k a)
    | none => .stop _
    | some s => (step s).choose_spec.1
  refine ⟨_,.gate k hk,fun z => ?_⟩
  rw [Gated.Plan.run]
  change (k (polarity z.1)).run z ↔ _
  cases e : polarity z.1 with
  | none => exact iff_of_true trivial (sleeping J z e)
  | some s => exact ((step s).choose_spec.2 z).trans (safe_bits J z e).symm

private theorem pair_scan (x : Bits n) (fit : ∀ s, ((sites J s).erase x).card ≤ p+q) :
    ∃ V : Tree J (p+1) q, Small J V ∧ ∀ z, V.run z ↔ (family J 0 0).Safe z := by
  have step (s : Bool) := scan_bits J (p := p) (q := q) s _ (erase_subset x _) (fit s)
  let next := fun (s : Bool) (y : Packet) =>
    if pick s y then (step s).choose else Gated.Plan.stop False
  let k := fun y : Packet => y.1.elim (Gated.Plan.stop True) (fun s => next s y)
  have hk (y : Packet) : Small J (k y) := by
    unfold k
    cases y.1 with
    | none => exact .stop _
    | some s =>
      change Small J (next s y)
      unfold next; split
      · exact (step s).choose_spec.1
      · exact .stop _
  refine ⟨_,.pair x k hk,fun z => ?_⟩
  rw [Gated.Plan.run]
  change (Option.elim (polarity z.1) _ (fun s => next s (packet (Gated.trace z x)))).run z ↔ _
  cases e : polarity z.1 with
  | none => exact iff_of_true trivial (sleeping J z e)
  | some s =>
    change (next s (packet (Gated.trace z x))).run z ↔ _
    rw [safe_bits J z e]
    have all : (∀ y ∈ sites J s, Wire J s y z.2 ≤ 1) ↔
        Wire J s x z.2 ≤ 1 ∧ ∀ y ∈ (sites J s).erase x, Wire J s y z.2 ≤ 1 := by
      constructor
      · intro h
        refine ⟨?_,fun y hy => h y (mem_erase.mp hy).2⟩
        by_cases hx : x ∈ sites J s
        · exact h x hx
        rw [Wire,zero_off _ _ _ _ _ hx]; exact zero_le_one
      · rintro ⟨a,h⟩ y hy
        by_cases he : y = x
        · exact he.symm ▸ a
        exact h y (mem_erase.mpr ⟨he,hy⟩)
    rw [all]
    by_cases he : Wire J s x z.2 ≤ 1
    · unfold next; rw [pick_eq,if_pos (decide_eq_true he),and_iff_right he]; exact (step s).choose_spec.2 z
    · simp [next,pick_eq,he,Gated.Plan.run]

theorem word_upper (fit : n+1 ≤ p+q ∨ (0 < p ∧ J.Nonempty ∧ n ≤ p+q)) :
    ∃ V : Tree J p q, Small J V ∧ ∀ z, V.run z ↔ (family J 0 0).Safe z := by
  rcases fit with h|⟨hp,⟨i,hi⟩,h⟩
  · cases q with
    | succ q => exact gate_scan J (by omega)
    | zero =>
      cases p with
      | zero => omega
      | succ p =>
        apply pair_scan J (false,fun _ => false)
        intro s; rw [card_erase_eq_ite,site_card]; split <;> omega
  · cases p with
    | zero => omega
    | succ p =>
      apply pair_scan J (key J true i)
      intro s
      have hx : key J true i ∈ sites J s := mem_image.mpr ⟨i,mem_univ i,by simp [key,hi]⟩
      rw [card_erase_of_mem hx,site_card]; omega

theorem bounded_words (hn : 0 < n) :
    (∃ V : Tree J p q, Small J V ∧ Robust J V) ↔
      n+1 ≤ p+q ∨ (0 < p ∧ J.Nonempty ∧ n ≤ p+q) := by
  refine ⟨fun ⟨V,_,ok⟩ => box_lower J hn V ok,fun h => ?_⟩
  obtain ⟨V,hv,ok⟩ := word_upper J h
  refine ⟨V,hv,fun z _ => ⟨(ok z).mpr,?_⟩⟩
  rintro ⟨x,hx⟩ accept
  rw [(ok z).mp accept x] at hx
  norm_num at hx

/-- The unbounded support discontinuity disappears on the box for disjoint
 detectors. This is equality of the complete score functions. -/
theorem bounded_cross {ε : ℝ} (lo : 0 ≤ ε) (hi : ε * 2 ≤ 1) (z : ℝ × Banks n) (hz : Bounded z)
    (x : Bits n) : ((cross (∅ : Finset (Fin n)) ε).defects 0 0).score z x =
      (family (∅ : Finset (Fin n)) 0 0).score z x := by
  let E : Finset (Fin n) := ∅
  suffices pos : max (Wire E true x z.2 + ε * Wire E false x z.2 - 1) 0 =
      max (Wire E true x z.2 - 1) 0 by
    rw [Gated.DefectFamily.score,Gated.DefectFamily.score]
    congr 1
    unfold Gated.DefectFamily.arm DefectFamily.score
    congr 1
    change max (1 * (arch E 0 0).a x z.2 + ε * (arch E 0 0).b x z.2 - 1) 0 =
      max (Wire E true x z.2 - 1) 0
    rw [← pos]
    change _ = max (1 * (arch E 0 0).a x z.2 + 0 * (arch E 0 0).b x z.2 +
      ε * (0 * (arch E 0 0).a x z.2 + 1 * (arch E 0 0).b x z.2) - 1) 0
    simp
  by_cases h : x ∈ sites E false
  · have ne : x ∉ sites E true := by
      intro m
      have := mem_inter.mpr (And.intro m h)
      simp [common,E] at this
    rw [Wire,zero_off E 0 0 true _ ne,zero_add]
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [Wire,at_key]
    have he := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hz.2.2 i)) lo).trans hi
    change max (ε * z.2.2 i - 1) 0 = _
    rw [max_eq_right (sub_nonpos.mpr he)]; norm_num
  · rw [show Wire E false x z.2 = 0 from zero_off _ _ _ _ _ h,mul_zero,add_zero]

end
end CircuitAudit.Keys
