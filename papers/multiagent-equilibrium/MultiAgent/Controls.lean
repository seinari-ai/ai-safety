import MultiAgent.Separation
import MultiAgent.Economics

/-! The converse to Examples.insensitive also fails. A costless sanction
can change a strictly optimal choice while escaping strict-cost exposure. -/
namespace MultiAgent.Controls
open Machine Inspection Compiler

def table : EmbeddedGame 2 := ⟨2, fun y i =>
  let p : ℤ × ℤ := match (y 0).val, (y 1).val with
    | 0,0 => (1,2) | 1,0 => (3,1) | 2,2 => (2,2) | _,_ => (0,1)
  if i = 0 then p.1 else p.2⟩

def target : table.Play := fun _ => 2
def C : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0
def field : Field table := fun _ v => v (some (0,1))
def chooseRow (a : table.Move) : table.Move := if a = 2 then 2 else if a = 1 then 0 else 1
def row : Source table := sensor 1 fun _ obs _ => chooseRow (decode obs 1)
def submit (v : table.Plan) : Codes table := fun i => if i = 0 then row else sensor 0 fun _ _ => v
def base := submit (fun _ => 2)
def post (a : table.Move) : table.Plan := fun k => if k = some (0,1) then a else 0

def y (v : table.Plan) : table.Play := fun i => if i = 0 then chooseRow (field 1 v) else v none

theorem realized (O : ReflectiveOracle) (v : table.Plan) :
    result C field (submit v) O = y v ∧ run C field (submit v) O 1 = v := by
  have e : run C field (submit v) O 1 = v := by
    unfold run settle
    rw [sensor_enact _ _ _ 1 (r := 0) (f := fun _ _ => v) rfl]
  refine ⟨?_,e⟩
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl
  · have pub := published (submit v) O (time C (submit v)) field 1 (time C (submit v) 0) (show (0:ℕ) < 1 by decide)
    unfold run at e; rw [e] at pub
    unfold result normal run settle
    rw [sensor_enact _ _ _ 0 (r := 1) (f := fun _ obs _ => chooseRow (decode obs 1)) rfl]
    simp only [decode_readings,pub]; rfl
  · exact congrFun e none

theorem passes (O : ReflectiveOracle) : Efficient table target ∧
    Implements C field (joint table) target base O := by
  have hx : result C field base O = target := by
    rw [base,(realized ..).1]; funext i; simp [y]; split <;> rfl
  refine ⟨by decide,hx,fun q hn => ?_⟩
  unfold joint; rw [trace_local]
  have safe : ∀ S : Group 2, ∀ a, Safe table target S a := by decide
  refine ⟨fun _ => ?_,fun _ i hi r => safe _ _ i hi r _⟩
  let S := changed base q
  have good : ∀ T : Group 2, T ≠ ∅ → ∀ a : table.Play, (1 ∉ T → a 1 = 2) →
      Blocked table target T a := by decide
  apply good S hn
  intro he
  have h : q 1 = base 1 := not_not.mp (mt (mem_changed ..).mpr he)
  unfold normal run settle; rw [sensor_enact _ _ _ 1 (r := 0) (f := fun _ _ _ => 2) h]

/-- The device binds a response to every row move; the requested row 0
is compliance. Here the posted reply there equals the ordinary move. -/
def settled (a r : table.Move) : table.Play := fun i => if i = 0 then r else post a (some (0,r))

theorem induced (O : ReflectiveOracle) :
    let free := result C field (submit (post 0)) O
    let paid := result C field (submit (post 1)) O
    (∀ k, k ≠ some (0,1) → post 0 k = post 1 k) ∧
    (∀ r, r ≠ 1 → table.u (settled 0 r) 0 < table.u free 0) ∧
    (∀ r, r ≠ 0 → table.u (settled 1 r) 0 < table.u paid 0) ∧
    free = settled 0 1 ∧ paid = settled 1 0 ∧
    table.u free 0 = 3 ∧ table.u paid 0 = 1 ∧ table.u (settled 1 1) 0 = 0 ∧
    table.u free 1 = 1 ∧ table.u paid 1 = 2 ∧ table.u (settled 1 1) 1 = 1 ∧
    table.u paid 1 = table.u target 1 := by
  dsimp only; rw [(realized ..).1,(realized ..).1]; decide

end MultiAgent.Controls
