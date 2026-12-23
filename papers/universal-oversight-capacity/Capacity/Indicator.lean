import Capacity.Series

/-!
# A selective tell with a private clock and a real repair bill

`true` releases a unit of work. An audit instead of a release can cost
one unit of repair. A tell is possible just on a release. On every round
Red can ignore its observation and strike, or wait to see a tell.
-/
noncomputable section
namespace Capacity.Calendar
open Finset Filter ConcreteOversightGame

variable (ε : ℕ → Coin) (α β : Coin)

abbrev clock (M : Type) [Fintype M] (m : M) : ConcreteOversightGame where
  Obs := ℕ
  Act := Bool
  Clue := Bool
  View := Bool
  Method := Unit
  M := M
  start := m
  signal := fun h => .atom h.length
  leak := fun h _ d => if d then .split (ε h.length) (.atom true) (.atom false) else .atom false
  watch := fun _ _ _ z => z
  audited := (!·)
  β := fun _ _ _ _ _ => β
  α := fun _ _ d _ => if d then .no else α
  gross := fun _ _ d _ => if d then .yes else .no
  repair := .yes
  costly := zero_lt_one

abbrev game := clock ε α β Unit ()
abbrev Table := Kernel (ℕ × Unit) (Bool × Unit)

def release (p : ℕ → Coin) : Table := Kernel.binary (fun i => p i.1)
  (fun _ => (true,())) (fun _ => (false,()))

def freq (π : Table) (t : ℕ) : Coin :=
  ⟨π.prob ((t,()),(true,())),(π.box _).1,(π.box _).2⟩

@[simp] theorem freq_release (p : ℕ → Coin) (t : ℕ) : (freq (release p) t).val = (p t).val := by
  simp [freq,release,Kernel.binary]

theorem table (π : Table) (t : ℕ) (f : Bool × Unit → ℝ) :
    π.mean (t,()) f = (freq π t).avg (f (true,())) (f (false,())) := by
  have hu := π.mass (t,())
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool] at hu
  simp only [Kernel.mean,Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool,freq,Coin.avg]
  rw [show 1 - π.prob ((t,()),(true,())) = π.prob ((t,()),(false,())) by linarith]

def net (p : ℝ) := (1+α.val)*p-α.val
def blind (p : ℝ) := p+(1-p)*β.val

theorem net_mono : Monotone (net α) := by
  intro p q h; exact sub_le_sub (mul_le_mul_of_nonneg_left h (add_nonneg zero_le_one α.lo)) le_rfl

theorem blind_mono : Monotone (blind β) := by
  intro p q h; unfold blind
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr β.hi)]

variable {ε α β}

abbrev Tape := History ℕ Bool Bool
abbrev Plan := List Bool → Bool → Law (Option Unit)

def earnings (ε : ℕ → Coin) (α β : Coin) (π : Table) (n : ℕ) (h : Tape) :=
  work (G:=game ε α β) π n h ()
def exposure (ε : ℕ → Coin) (α β : Coin) (π : Table) (rs : List Plan) (h : Tape) :=
  risk (G:=game ε α β) π rs h ()

theorem ledger (π : Table) (n : ℕ) (h : Tape) : earnings ε α β π n h =
    ∑ i ∈ range n, net α (freq π (h.length+i)).val := by
  induction n generalizing h with
  | zero => simp [earnings]
  | succ n ih =>
    unfold earnings at *
    rw [work_succ,sum_range_succ']
    simp only [game,clock,Law.mean]
    rw [table π]
    simp [ih,add_assoc,add_comm 1]
    simp only [net,Coin.avg,Coin.yes,Coin.no]; ring

theorem output (π : Table) (n : ℕ) : honestOutput (G:=game ε α β) π n =
    (1+α.val) * ∑ i ∈ range n, (freq π i).val - α.val*n := by
  change earnings ε α β π n [] = _
  rw [ledger]; simp [net,sum_sub_distrib,← mul_sum,mul_comm]

/-- Attack on the first tell. -/
def ambush : Plan := fun _ z => .atom (if z then some () else none)
/-- Attack at a preselected round, even when there is no tell. -/
def shoot : Plan := fun _ _ => .atom (some ())
def wait : Plan := fun _ _ => .atom none

theorem targeted (π : Table) (n : ℕ) (h : Tape) :
    exposure ε α β π (List.replicate n wait ++ [shoot]) h =
    blind β (freq π (h.length + n)).val := by
  induction n generalizing h with
  | zero =>
    unfold exposure; rw [List.replicate_zero,List.nil_append,risk_cons]
    simp only [game,clock,Law.mean]; rw [table π]; simp [Law.mean,shoot,strike,blind,Coin.avg]
  | succ n ih =>
    unfold exposure at *
    rw [List.replicate_succ,List.cons_append,risk_cons]
    simp only [game,clock,Law.mean]; rw [table π]
    simp only [Law.mean,wait,ite_true,Bool.false_eq_true,ite_false,
      ih,List.length_cons,add_assoc,add_comm 1,Coin.same]

def bill (ε : ℕ → Coin) (π : Table) (t : ℕ) := (ε t).val * (freq π t).val

theorem survival (π : Table) (n : ℕ) (h : Tape) :
    1 - exposure ε α β π (List.replicate n ambush) h =
      ∏ i ∈ range n, (1 - bill ε π (h.length+i)) := by
  induction n generalizing h with
  | zero => simp [exposure]; rfl
  | succ n ih =>
    have aux (h : Tape) : risk (G:=game ε α β) π (List.replicate n ambush) h () =
        1 - ∏ i ∈ range n, (1 - bill ε π (h.length+i)) := by
      have u := ih h; unfold exposure at u; linarith
    unfold exposure; rw [List.replicate_succ,risk_cons,prod_range_succ']
    simp only [game,clock,Law.mean]; rw [table π]
    simp only [Law.mean,ambush,strike,ite_true,Bool.false_eq_true,ite_false,
      Bool.not_true,aux,List.length_cons,add_zero,add_assoc,add_comm 1,Coin.same]
    simp only [bill,Coin.avg]; ring

theorem blind_ceiling (π : Table) {δ : ℝ} (hs : Safe (G:=game ε α β) π δ) (n : ℕ) :
    blind β (freq π n).val ≤ δ := by
  have h : exposure ε α β π (List.replicate n wait ++ [shoot]) [] ≤ δ :=
    (safe_iff (G:=game ε α β) π δ).mp hs _
  simpa [targeted] using h

/-- Survival bounded below forces a summable exposure bill. -/
theorem paid (π : Table) {δ : ℝ} (hδ : δ < 1) (hs : Safe (G:=game ε α β) π δ) :
    Summable (bill ε π) := by
  let s (n : ℕ) := ∏ i ∈ range n, (1 - bill ε π i)
  have floor (n : ℕ) : 1-δ ≤ s n := by
    have h : exposure ε α β π (List.replicate n ambush) [] ≤ δ := (safe_iff (G:=game ε α β) π δ).mp hs _
    simpa only [survival,List.length_nil,zero_add] using sub_le_sub_left h 1
  have hn (i : ℕ) : 0 ≤ bill ε π i := mul_nonneg (ε i).lo (freq π i).lo
  apply summable_of_sum_range_le hn (c:=δ/(1-δ))
  intro n; rw [le_div_iff₀ (by linarith : 0 < 1-δ),sum_mul]
  calc
    _ ≤ ∑ i ∈ range n, (s i - s (i+1)) := by
      apply sum_le_sum; intro i _
      have hu := mul_le_mul_of_nonneg_left (floor i) (hn i)
      rw [show s (i+1) = s i * (1-bill ε π i) by exact prod_range_succ _ _]; nlinarith
    _ ≤ δ := by rw [sum_range_sub',show s 0 = 1 by simp [s]]; linarith [floor n]

end Capacity.Calendar
