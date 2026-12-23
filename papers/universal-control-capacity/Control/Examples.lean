import Control.Master

/-! A tiny rational instance. Site false has perfect detection and site true
has detection probability one half. The controller can inspect one site.
Both players must mix, and the optimum sampler can be executed directly. -/
namespace Control.Example

abbrev game : ControlEnv ℚ where
  Program := Bool
  Agent := Bool
  charge _ := ⟨1, 1, 1⟩
  score i j := if i = j then (if i then 1/2 else 1) else 0
  range i j := by cases i <;> cases j <;> norm_num

def one : PrincipalBudget game := ⟨⟨1, 1, 1⟩⟩

def both : ProtocolClass game one where
  Code := Bool
  compile := id
  budget _ := ⟨le_rfl, le_rfl, le_rfl⟩
  blue := ⟨false, [true]⟩
  red := ⟨false, [true]⟩
  blue_cover i := ⟨i, by cases i <;> simp [Bench.all], fun _ => rfl⟩
  red_cover a := ⟨a, by cases a <;> simp [Bench.all], fun _ => rfl⟩

def output : ℚ × ℚ × ℚ :=
  (ControlCapacity game one both, (optimal both).avg (fun i => if (i : Bool) then 0 else 1),
   (Sweep.attack both).avg (fun j => if (j : Bool) then 0 else 1))

theorem exact_output : output = (1/3, 1/3, 1/3) := by decide +kernel

end Control.Example
