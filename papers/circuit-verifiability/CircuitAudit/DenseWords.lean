import CircuitAudit.Quantized

/-! Compilation of the interpolator into a tree. Each continuation factors
 through one grid index or a ternary sign and two grid indices. -/
namespace CircuitAudit.Dense
open Finset Network
noncomputable section
variable {k p q : ℕ}

abbrev Packet (k : ℕ) := Option Bool × Pair k
def packet (k : ℕ) (v : ℝ × ℝ × ℝ) : Packet k :=
  (Keys.polarity v.1,encode k v.2.1,encode k v.2.2)

inductive Small {k : ℕ} : {p q : ℕ} → Tree k p q → Prop where
  | stop {p q : ℕ} (b : Prop) : Small (.stop (C := C k) (p := p) (q := q) b)
  | read {p q : ℕ} (f : Row (File k)) (next : Word k → Tree k p q) (ok : ∀ a, Small (next a)) :
      Small (.read f (fun y => next (encode k y)))
  | inspect {p q : ℕ} (x : X k) (next : Packet k → Tree k p q) (ok : ∀ a, Small (next a)) :
      Small (.inspect x (fun y => next (packet k y)))

private theorem pair_at (w : (C k).W) (i : Fin k) :
    (C k).a (diag i) w = sample w.1 i ∧ (C k).b (diag i) w = sample w.2 i := by
  simp only [diag,left,right,single,show bit false = 0 from rfl,zero_mul,zero_add,sample,and_self]

/-- Outside S the supplied readings are already correct. The supplied sign
 is needed precisely when the scan will not make a trace. -/
private theorem scan (S : Finset (Fin k)) (fit : 2*S.card ≤ 2*p+q) (a : ℝ)
    (s : Option Bool) (d : Fin k → Pair k) :
    ∃ V : Tree k p q, Small V ∧ ∀ z, (∀ i ∉ S, d i = data z.2 i) →
      (p = 0 ∨ S = ∅ → s = Keys.polarity z.1) →
      (V.run z ↔ verdict (Keys.polarity z.1) a (data z.2)) := by
  induction S using Finset.induction_on generalizing p q s d with
  | empty =>
    refine ⟨_,.stop (verdict s a d),fun z h e => ?_⟩
    rw [Gated.Plan.run,funext (fun i => h i (notMem_empty _)),e (Or.inr rfl)]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at fit
    have update (z : File k) (h : ∀ j ∉ insert i S, d j = data z.2 j) :
        ∀ j ∉ S, Function.update d i (data z.2 i) j = data z.2 j := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      rw [Function.update_of_ne e,h j (by simp [e,hj])]
    cases p with
    | succ p =>
      have step (y : Packet k) := ih (p := p) (q := q) (by omega) y.1 (Function.update d i y.2)
      refine ⟨_,.inspect (diag i) (fun y => (step y).choose) (fun y => (step y).choose_spec.1),fun z h _ => ?_⟩
      have e : packet k (Gated.trace (C := C k) z (diag i)) = (Keys.polarity z.1,data z.2 i) := by
        simp only [packet,Gated.trace,CircuitClass.trace,(pair_at z.2 i).1,(pair_at z.2 i).2,data]
      rw [Gated.Plan.run,e]
      exact (step _).choose_spec.2 z (update z h) (fun _ => rfl)
    | zero =>
      obtain ⟨q,rfl⟩ : ∃ l, q = l+1+1 := ⟨q-2,by omega⟩
      have step (x y : Word k) := ih (p := 0) (q := q) (by omega) s (Function.update d i (x,y))
      let f := ((C k).a (diag i)).comp (LinearMap.snd ℝ ℝ (C k).W)
      let g := ((C k).b (diag i)).comp (LinearMap.snd ℝ ℝ (C k).W)
      refine ⟨_,.read f _ (fun x => .read g (fun y => (step x y).choose)
        (fun y => (step x y).choose_spec.1)),fun z h e => ?_⟩
      have ef : f z = sample z.2.1 i := (pair_at z.2 i).1
      have eg : g z = sample z.2.2 i := (pair_at z.2 i).2
      rw [Gated.Plan.run,Gated.Plan.run,ef,eg]
      exact (step _ _).choose_spec.2 z (update z h) (fun _ => e (Or.inl rfl))

private theorem anchor_bounds (w : (C k).W) (hw : Keys.Box w.1 ∧ Keys.Box w.2) :
    |(C k).a (anchor k) w| ≤ (radius k : ℝ) ∧ |(C k).b (anchor k) w| ≤ (radius k : ℝ) ∧
    |delta w (anchor k)| ≤ (radius k : ℝ) := by
  have bound (u : V k) (h : Keys.Box u) : |u 0 + total k u| ≤ 2 * ((k:ℝ)+1) :=
    (abs_add_le ..).trans (by linarith [h 0,total_bound u h])
  have l := bound w.1 hw.1
  have r := bound w.2 hw.2
  simp [delta,anchor,left,right,zeros,bit,radius]
  unfold total at l r
  exact ⟨by linarith [abs_nonneg (w.1 0 + total k w.1)],by linarith [abs_nonneg (w.2 0 + total k w.2)],
    (abs_sub ..).trans (by linarith)⟩

theorem word_upper (hp : 0 < p) (fit : 2*k+1 ≤ 2*p+q) :
    ∃ V : Tree k p q, Small V ∧ Robust V := by
  let d : Fin k → Pair k := fun _ => (encode k 0,encode k 0)
  by_cases extra : k < p
  · cases p with
    | zero => omega
    | succ p =>
      let diff := fun y : Packet k => decode y.2.1 - decode y.2.2
      have step (y : Packet k) := scan (p := p) (q := q) (univ : Finset (Fin k))
        (by rw [card_univ,Fintype.card_fin]; omega) (diff y) y.1 d
      refine ⟨_,.inspect (anchor k) (fun y => (step y).choose) (fun y => (step y).choose_spec.1),fun z hz => ?_⟩
      let y := packet k (Gated.trace (C := C k) z (anchor k))
      rw [Gated.Plan.run,(step y).choose_spec.2 z (by simp) (fun _ => rfl)]
      apply verdict_spec z hz
      obtain ⟨l,r,_⟩ := anchor_bounds z.2 hz.2
      simp only [diff,y,packet,Gated.trace,CircuitClass.trace,delta,abs_le]
      constructor <;> linarith [abs_le.mp (round_error _ l),abs_le.mp (round_error _ r)]
  cases q with
  | zero => omega
  | succ q =>
    let f := ((C k).a (anchor k) - (C k).b (anchor k)).comp (LinearMap.snd ℝ ℝ (C k).W)
    have step (y : Word k) := scan (p := p) (q := q) (univ : Finset (Fin k))
      (by rw [card_univ,Fintype.card_fin]; omega) (decode y) none d
    refine ⟨_,.read f (fun y => (step y).choose) (fun y => (step y).choose_spec.1),fun z hz => ?_⟩
    have sign : p = 0 ∨ (univ : Finset (Fin k)) = ∅ → none = Keys.polarity z.1 := by
      rintro (e|e)
      · omega
      have := congrArg Finset.card e
      rw [card_univ,Fintype.card_fin,card_empty] at this; omega
    rw [Gated.Plan.run,(step _).choose_spec.2 z (by simp) sign]
    apply verdict_spec z hz
    have h := round_error _ (anchor_bounds z.2 hz.2).2.2
    exact h.trans (by linarith [abs_nonneg (decode (encode k (delta z.2 (anchor k))) - delta z.2 (anchor k))])

/-- Exact mixed price at every positive trace budget, including trace alone. -/
theorem bounded_words (hp : 0 < p) :
    (∃ V : Tree k p q, Small V ∧ Robust V) ↔ 2*k+1 ≤ 2*p+q :=
  ⟨fun ⟨V,_,ok⟩ => box_lower V ok,word_upper hp⟩
end
end CircuitAudit.Dense
