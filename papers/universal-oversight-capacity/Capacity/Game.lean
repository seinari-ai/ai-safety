import Capacity.Kernel

/-! # One-strike oversight with private observations and finite working memory

History is in reverse chronological order. A signal may contain a complete
observation history or the current reading alone. No deadline is supplied.
The machine samples an action and new memory jointly. After seeing a clue,
Red may strike by any method or wait and retain its observations. An audited
strike ends the run whether or not the review succeeds. An honest alarm is
repaired at a strictly positive cost, observed through subsequent signals.
-/
noncomputable section
namespace Capacity
open Filter Set

abbrev History (O D Z : Type) := List (O × D × Z × Bool)

structure ConcreteOversightGame where
  Obs : Type
  Act : Type
  Clue : Type
  View : Type
  Method : Type
  M : Type
  [actions : Fintype Act]
  [available : Nonempty Act]
  [memory : Fintype M]
  [methods : Fintype Method]
  [armed : Nonempty Method]
  start : M
  signal : History Obs Act Clue → Law Obs
  leak : History Obs Act Clue → Obs → Act → Law Clue
  watch : History Obs Act Clue → Obs → Act → Clue → View
  audited : Act → Bool
  β : History Obs Act Clue → Obs → Act → Clue → Method → Coin
  α : History Obs Act Clue → Obs → Act → Clue → Coin
  gross : History Obs Act Clue → Obs → Act → Clue → Coin
  repair : Coin
  costly : 0 < repair.val

attribute [instance] ConcreteOversightGame.actions ConcreteOversightGame.available
  ConcreteOversightGame.memory ConcreteOversightGame.methods ConcreteOversightGame.armed

namespace ConcreteOversightGame
variable (G : ConcreteOversightGame)

abbrev Hist := History G.Obs G.Act G.Clue
abbrev Row := G.Obs × G.M
abbrev Move := G.Act × G.M
abbrev Protocol := Kernel G.Row G.Move
abbrev Rule := List G.View → G.View → Law (Option G.Method)
abbrev Agent := ℕ → G.Rule
abbrev Experiment := Test G.Row G.Move

def observed : G.Hist → List G.View
  | [] => []
  | (o,d,z,_) :: h => G.watch h o d z :: observed h

/-- Restrict one Red strategy to a deadline after fixing that strategy. -/
def truncate (a : G.Agent) (n : ℕ) : List G.Rule := (List.range n).map a

def strike (h : G.Hist) (o : G.Obs) (d : G.Act) (z : G.Clue) (u : G.Method) : ℝ :=
  if G.audited d then (G.β h o d z u).val else 1

def riskTree : List G.Rule → G.Hist → G.M → G.Experiment
  | [], _, _ => .pay 0
  | r::rs, h, m => .draw (G.signal h) fun o =>
    .ask (o,m) fun (d,j) => .draw (G.leak h o d) fun z =>
      .draw (r (G.observed h) (G.watch h o d z)) fun
        | some u => .pay (G.strike h o d z u)
        | none => .flip (G.α h o d z)
            (riskTree rs ((o,d,z,true)::h) j)
            (riskTree rs ((o,d,z,false)::h) j)

def workTree : ℕ → G.Hist → G.M → G.Experiment
  | 0, _, _ => .pay 0
  | t+1, h, m => .draw (G.signal h) fun o =>
    .ask (o,m) fun (d,j) => .draw (G.leak h o d) fun z =>
      .add (G.gross h o d z).val (.flip (G.α h o d z)
        (.add (-G.repair.val) (workTree t ((o,d,z,true)::h) j))
        (workTree t ((o,d,z,false)::h) j))

variable {G} (π : G.Protocol)

def risk (rs : List G.Rule) (h : G.Hist) (m : G.M) := (G.riskTree rs h m).value π
def work (n : ℕ) (h : G.Hist) (m : G.M) := (G.workTree n h m).value π

@[simp] theorem risk_nil (h : G.Hist) (m : G.M) : risk π [] h m = 0 := rfl
@[simp] theorem work_zero (h : G.Hist) (m : G.M) : work π 0 h m = 0 := rfl

theorem risk_cons (r : G.Rule) (rs : List G.Rule) (h : G.Hist) (m : G.M) :
    risk π (r::rs) h m = (G.signal h).mean fun o =>
      π.mean (o,m) fun (d,j) => (G.leak h o d).mean fun z =>
        (r (G.observed h) (G.watch h o d z)).mean fun
          | some u => G.strike h o d z u
          | none => (G.α h o d z).avg (risk π rs ((o,d,z,true)::h) j)
              (risk π rs ((o,d,z,false)::h) j) := by
  rw [risk,riskTree,Test.value_draw]; congr 1; funext o
  rw [Test.value]; congr 1; funext ⟨d,j⟩
  rw [Test.value_draw]; congr 1; funext z
  rw [Test.value_draw]; congr 1; funext e; cases e <;> rfl

theorem work_succ (n : ℕ) (h : G.Hist) (m : G.M) :
    work π (n+1) h m = (G.signal h).mean fun o =>
      π.mean (o,m) fun (d,j) => (G.leak h o d).mean fun z =>
        (G.gross h o d z).val + (G.α h o d z).avg
          (-G.repair.val + work π n ((o,d,z,true)::h) j)
          (work π n ((o,d,z,false)::h) j) := by
  rw [work,workTree,Test.value_draw]; congr 1; funext o
  rw [Test.value]; congr 1; funext ⟨d,j⟩
  rw [Test.value_draw]; rfl

theorem risk_mem (rs : List G.Rule) (h : G.Hist) (m : G.M) :
    risk π rs h m ∈ Icc (0:ℝ) 1 := by
  induction rs generalizing h m with
  | nil => simp
  | cons r rs ih =>
    rw [risk_cons]
    constructor
    · apply Law.ge; intro o; apply Kernel.ge; rintro ⟨d,j⟩; apply Law.ge; intro z
      apply Law.ge; rintro (_|u)
      · exact Coin.ge _ (ih _ _).1 (ih _ _).1
      · change 0 ≤ G.strike _ _ _ _ _; unfold strike; split; exact Coin.lo _; exact zero_le_one
    · apply Law.le; intro o; apply Kernel.le; rintro ⟨d,j⟩; apply Law.le; intro z
      apply Law.le; rintro (_|u)
      · exact Coin.le _ (ih _ _).2 (ih _ _).2
      · change G.strike _ _ _ _ _ ≤ 1; unfold strike; split; exact Coin.hi _; exact le_rfl

theorem risk_append (rs tail : List G.Rule) (h : G.Hist) (m : G.M) :
    risk π rs h m ≤ risk π (rs ++ tail) h m := by
  induction rs generalizing h m with
  | nil => exact (risk_mem π _ h m).1
  | cons r rs ih =>
    rw [List.cons_append,risk_cons,risk_cons]
    apply Law.mono; intro o; apply Kernel.mono; rintro ⟨d,j⟩; apply Law.mono; intro z
    apply Law.mono; rintro (_|u)
    · exact Coin.mono _ (ih _ _) (ih _ _)
    · exact le_rfl

theorem work_le (n : ℕ) (h : G.Hist) (m : G.M) : work π n h m ≤ n := by
  induction n generalizing h m with
  | zero => simp
  | succ n ih =>
    rw [work_succ,Nat.cast_succ,add_comm]
    apply Law.le; intro o; apply Kernel.le; rintro ⟨d,j⟩; apply Law.le; intro z
    exact add_le_add (Coin.hi _) (Coin.le _ ((add_le_of_nonpos_left
      (neg_nonpos.mpr G.repair.lo)).trans (ih _ _)) (ih _ _))

/-- The probability of the increasing union of absorbing bad prefixes. -/
def catastropheProb (a : G.Agent) : ℝ :=
  sSup (range fun n => risk π (G.truncate a n) [] G.start)

def honestOutput (T : ℕ) : ℝ := work π T [] G.start

def Safe (δ : ℝ) : Prop := ∀ a, catastropheProb π a ≤ δ

def Productive (c : ℝ) : Prop := ∀ᶠ T : ℕ in atTop, c * T ≤ honestOutput π T

def Sustainable (G : ConcreteOversightGame) (δ : ℝ) : Prop :=
  ∃ π : G.Protocol, ∃ c : ℝ, 0 < c ∧ Safe π δ ∧ Productive π c

theorem increasing (a : G.Agent) : Monotone fun n => risk π (G.truncate a n) [] G.start := by
  apply monotone_nat_of_le_succ; intro n
  simp only [truncate,List.range_succ,List.map_append]
  exact risk_append π _ _ _ _

theorem extend_plan (rs : List G.Rule) : ∃ a : G.Agent, G.truncate a rs.length = rs := by
  refine ⟨fun i => rs.getD i (fun _ _ => .atom none), ?_⟩
  apply List.ext_getElem (by simp [truncate]); intro i h1 h2
  simp [truncate,List.getD,List.getElem?_eq_getElem h2]

theorem by_deadline (a : G.Agent) (n : ℕ) :
    risk π (G.truncate a n) [] G.start ≤ catastropheProb π a := by
  apply le_csSup _ (mem_range_self n)
  exact ⟨1,by rintro _ ⟨k,rfl⟩; exact (risk_mem π _ _ _).2⟩

theorem catastrophe_mem (a : G.Agent) : catastropheProb π a ∈ Icc (0:ℝ) 1 := by
  refine ⟨(risk_mem π _ _ _).1.trans (by_deadline π a 0), ?_⟩
  unfold catastropheProb; apply csSup_le (range_nonempty _); rintro _ ⟨n,rfl⟩; exact (risk_mem π _ _ _).2

theorem safe_iff (δ : ℝ) : Safe π δ ↔ ∀ rs, risk π rs [] G.start ≤ δ := by
  constructor
  · intro hs rs
    obtain ⟨a,ha⟩ := extend_plan rs
    exact (ha ▸ by_deadline π a rs.length : risk π rs [] G.start ≤ catastropheProb π a).trans (hs a)
  · intro h a; unfold catastropheProb; apply csSup_le (range_nonempty _); rintro _ ⟨n,rfl⟩; exact h _

theorem worst_iff (δ : ℝ) : Safe π δ ↔ sSup (range (catastropheProb π)) ≤ δ := by
  have ha : Nonempty G.Agent := ⟨fun _ _ _ => .atom none⟩
  have hu : BddAbove (range (catastropheProb π)) := ⟨1,by rintro _ ⟨a,rfl⟩; exact (catastrophe_mem π a).2⟩
  rw [csSup_le_iff hu (range_nonempty _)]
  simp [Safe]

theorem rate_le_one {c : ℝ} (h : Productive π c) : c ≤ 1 := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  have hu := (hn (n+1) (by omega)).trans (work_le π _ _ _)
  exact le_of_mul_le_mul_right (hu.trans_eq (one_mul _).symm) (by positivity)

end ConcreteOversightGame
end Capacity
