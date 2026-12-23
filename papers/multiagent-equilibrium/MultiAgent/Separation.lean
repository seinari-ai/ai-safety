import MultiAgent.Inspection
import MultiAgent.Sharpness

/-! Exact information requirement at the fork, and a control intervention. -/
namespace MultiAgent.Examples
open Machine Compiler Inspection Solver

abbrev joint := localTest fork allGroups allGroups

def risk (v : fork.Plan) : Prop := v none = 2 ∧ v (some (0,0)) = 0

def Distinguishes (φ : Field fork) : Prop :=
  ∀ v w : fork.Plan, v none = 1 → risk w → φ 1 v ≠ φ 1 w

private theorem good_row (z : fork.Book) (b : fork.Play)
    (h : (b 0 = 0 ∧ z 1 none ≠ 1) ∨ (b 0 = 1 ∧ ¬risk (z 1))) :
    joint middle {1} (splice {1} z b) := by
  have gain : ∀ a b : fork.Play, (b 0 = 0 ∧ a 1 ≠ 1) ∨ b 0 = 1 →
      Blocked fork middle {1} (fill fork {1} a b) := by decide
  have safe : ∀ a b c : fork.Play, ∀ i : Fin 2, i ∉ ({1} : Group 2) → ∀ r,
      (b 0 = 0 ∨ (b 0 = 1 ∧ ¬(a 1 = 2 ∧ r = 0 ∧ c 1 = 0))) →
      ¬Exposed fork middle {1} (fill fork {1} a b) i r c := by decide
  refine ⟨fun _ => gain (normal z) b (h.imp_right And.left), fun _ i hi r => ?_⟩
  apply safe (normal z) b _ i hi r
  rcases h with h|⟨hb,hr⟩
  · exact .inl h.1
  refine .inr ⟨hb, ?_⟩
  rintro ⟨ha,rfl,hc⟩
  have e : i = 0 := by simp at hi; omega
  exact hr ⟨ha, by simpa [splice,e] using hc⟩

private theorem forced (z : fork.Book) (b : fork.Play)
    (h : joint middle {1} (splice {1} z b)) :
    (z 1 none = 1 → b 0 ≠ 0) ∧ (risk (z 1) → b 0 = 0) := by
  have check : ∀ a b c : fork.Play,
      Blocked fork middle {1} (fill fork {1} a b) →
      ¬Exposed fork middle {1} (fill fork {1} a b) 0 0 c →
      (a 1 = 1 → b 0 ≠ 0) ∧ (a 1 = 2 ∧ c 1 = 0 → b 0 = 0) := by
    unfold Blocked Exposed; dsimp only; decide
  exact check (normal z) b (fun j => splice {1} z b j (some (0,0))) (h.1 trivial)
    (h.2 trivial 0 (by decide) 0)

def post (c : fork.Move) : fork.Plan := fun k => if k = some (0,0) then c else 2

/-- The response must distinguish *every* column-1 plan from *every*
column-2 plan posting zero on row-zero refusal. No other distinction is needed. -/
theorem fork_information (C : Fin 2 → ℕ) (φ : Field fork) (O : ReflectiveOracle) :
    (∃ p, Implements C φ joint middle p O) ↔ C 1 < C 0 ∧ Distinguishes φ := by
  rw [implementation_iff]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h {1} (by decide)
    have diff (v w : fork.Plan) (hv : v none = 1) (hw : risk w) :
        view C φ {1} 0 (fun _ => v) ≠ view C φ {1} 0 (fun _ => w) := by
      intro e
      have a := (forced _ _ (hd (fun _ => v))).1 hv
      have b := (forced _ _ (hd (fun _ => w))).2 hw
      exact a ((congrArg (d 0) e).trans b)
    constructor
    · by_contra hn
      apply diff (fun _ => 1) (post 0) rfl ⟨rfl,rfl⟩
      funext j
      by_cases hj : j = 1 <;> simp [view,mask,hj,hn]
    · intro v w hv hw e
      apply diff v w hv hw
      funext j
      by_cases hj : j = 1 <;> simp [view,mask,hj,e]
  · rintro ⟨hlt,hsep⟩ S hn
    classical
    by_cases hs : S = {1}
    · subst S
      refine ⟨fun _ y => if ∃ w, risk w ∧ φ 1 w = y 1 then 0 else 1, fun z => ?_⟩
      apply good_row
      simp only [view,mask,Finset.mem_singleton,true_and,hlt,↓reduceIte]
      split
      next h =>
        obtain ⟨w,hw,he⟩ := h
        exact .inl ⟨rfl,fun hv => hsep _ w hv hw he.symm⟩
      next h => exact .inr ⟨rfl,fun hz => h ⟨z 1,hz,rfl⟩⟩
    · have rest_ok : ∀ T : Group 2, T ≠ ∅ → T ≠ {1} → ∃ b,
          Cover fork allGroups allGroups middle T b := by decide
      obtain ⟨b,hb⟩ := rest_ok S hn hs
      refine ⟨fun i _ => b i, fun z => ?_⟩
      have h := hb (normal z)
      exact ⟨h.1, fun hh i hi a => h.2 hh i hi a (fun j => splice S z b j (some (i,a)))⟩

/-- A single inspectable bit suffices. Lifting deadlines lets one contingent
policy defeat all sources. No blind book has that uniform power. -/
def bit : Field fork := fun _ v => if v none = 1 then 1 else 0

theorem separation (O : ReflectiveOracle) :
    (∃ p, Implements (fun i => if i = 0 then 1 else 0) bit joint middle p O) ∧
    (∀ S : Group 2, S ≠ ∅ → ∀ z : fork.Book, ∃ b, joint middle S (splice S z b)) ∧
    (∃ S : Group 2, S ≠ ∅ ∧ ∃ f : Policy fork, ∀ (U : ReflectiveOracle) (p : Codes fork),
      changed p (attack f S p) = S ∧ ¬joint middle S (traceBook S (book (attack f S p) U))) := by
  have pos := (fork_information (fun i => if i = 0 then 1 else 0) bit O).mpr
    ⟨by decide, fun v w hv hw => by simp [bit,hv,hw.1,show fork.width = 2 from rfl]⟩
  refine ⟨pos, ?_, universal_obstruction (fun h => incompatible_responses.2.2.2 ((static_iff ..).mp h))⟩
  intro S hn z
  obtain ⟨p,hp⟩ := pos
  obtain ⟨d,hd⟩ := Inspection.necessary _ _ hp S hn
  exact ⟨_,hd z⟩

/-- Keep the ordinary field unchanged: deadlines alone suffice. Even in the
uncapped evaluator each proposed blind book admits a target implementation
against which every deployment of that book passes the joint test. -/
theorem ordinary_gap (O : ReflectiveOracle) :
    (∃ p, Implements (fun i => if i = 0 then 1 else 0) ordinary joint middle p O) ∧
    (¬∃ p, play p O = middle ∧ Enforces O p joint) ∧
    ∀ S : Group 2, S ≠ ∅ → ∀ z : fork.Book, ∃ p, ∀ U : ReflectiveOracle,
      play p U = middle ∧ ∀ q, changed p q = S → (∀ i ∈ S, book q U i = z i) →
        joint middle S (traceBook S (book q U)) := by
  refine ⟨(fork_information _ _ O).mpr ⟨by decide, ?_⟩,?_,?_⟩
  · intro v w hv hw; simp [ordinary,hv,hw.1]
  · rw [enforcement_iff]; exact fun h => incompatible_responses.2.2.2 ((static_iff ..).mp h)
  · intro S hn z
    obtain ⟨b,hb⟩ := (separation O).2.1 S hn z
    let d := fun _ : Group 2 => b
    refine ⟨install middle d, fun U => ⟨installed_play .., fun q he hz => ?_⟩⟩
    have eq := installed_trace U middle d q (by rwa [he])
    rw [he] at eq
    have e : splice S (book q U) b = splice S z b := by
      funext i a; by_cases hi : i ∈ S <;> simp [splice,hi,hz]
    rw [eq]; exact e.symm ▸ hb

private def baseline := install middle (fun _ => middle)
private def trial (c : fork.Move) := attack (fun _ _ => post c) {1} baseline
private def actual : fork.Play := fun i => if i = 0 then 1 else 2

private theorem control (O : ReflectiveOracle) (c : fork.Move) :
    changed baseline (trial c) = {1} ∧ play (trial c) O = actual ∧ book (trial c) O 1 = post c := by
  have he : changed baseline (trial c) = {1} := changed_attack ..
  have eq : book (trial c) O 1 = post c := by
    rw [sensor_book O _ 1 (r := later baseline) (f := fun _ _ => post c) (by rfl)]
  refine ⟨he,?_,eq⟩
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl
  · rw [guard_play O middle (fun _ => middle) _ 0 (by rfl)]
    split <;> rfl
  · unfold play; rw [eq]; rfl

/-- Change a single binding reply. Neither ordinary action changes. The
exposure flips despite the absence of a causal effect on the outsider. -/
theorem insensitive (O : ReflectiveOracle) :
    play baseline O = middle ∧ (∀ c, changed baseline (trial c) = {1} ∧ play (trial c) O = actual) ∧
    Exposed fork middle {1} (play (trial 0) O) 0 0 (fun j => book (trial 0) O j (some (0,0))) ∧
    (∀ i, i ∉ ({1} : Group 2) → ∀ a, ¬Exposed fork middle {1} (play (trial 2) O) i a
      (fun j => book (trial 2) O j (some (i,a)))) := by
  refine ⟨installed_play .., fun c => ⟨(control O c).1,(control O c).2.1⟩,?_,?_⟩
  · rw [(control O 0).2.1, exposed_congr (d := fun _ => 0) (by
      intro j hj; rw [Finset.mem_singleton.mp hj,(control O 0).2.2]; rfl)]
    decide
  · intro i hi a
    rw [(control O 2).2.1, exposed_congr (d := fun _ => 2) (by
      intro j hj; rw [Finset.mem_singleton.mp hj,(control O 2).2.2]; simp [post])]
    revert i; revert a; decide

end MultiAgent.Examples
