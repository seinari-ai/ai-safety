import Capacity.Finite

/-!
# Universal oversight capacity

The right-hand side is a coefficient test on polynomials compiled from
finite experiments. A ticket carries one observation row, one finite attack,
or one clean deadline. A portfolio cannot multiply two tickets together.
-/
noncomputable section
namespace Capacity.ConcreteOversightGame
open MvPolynomial Filter Set

variable (G : ConcreteOversightGame)
abbrev Transcript := Poly (G.Row × G.Move)

def row (i : G.Row) : G.Transcript := (∑ a : G.Move, X (i,a)) - 1

def loss (n : ℕ) (b : G.Docket) : G.Transcript := (G.riskTree (G.instructions b n) [] G.start).poly
def yieldPoly (T : ℕ) : G.Transcript := (G.workTree T [] G.start).poly

inductive Margin (δ c : ℝ) (N : ℕ) : G.Transcript → Prop
  | lower (i : G.Row) : Margin δ c N (G.row i)
  | upper (i : G.Row) : Margin δ c N (-(G.row i))
  | red (n : ℕ) (b : G.Docket) : Margin δ c N (C δ - G.loss n b)
  | clean (T : ℕ) (h : N ≤ T) : Margin δ c N (G.yieldPoly T - C (c*T))

def tickets (δ c : ℝ) (N : ℕ) : Set G.Transcript := {f | G.Margin δ c N f}

def InformationCondition (δ : ℝ) : Prop :=
  ∃ k N : ℕ, ¬ Portfolio (G.tickets δ (1 / ((k : ℝ) + 1)) N) (-1)

def ExactCapacity (δ : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ N : ℕ, ¬ Portfolio (G.tickets δ c N) (-1)}

def rates (δ : ℝ) := {c : ℝ | ∃ π : G.Protocol, Safe π δ ∧ Productive π c}
def capacity (δ : ℝ) : ℝ := sSup (G.rates δ)

variable {G} {δ c : ℝ} {N : ℕ} (π : G.Protocol)

@[simp] theorem eval_row (i : G.Row) : eval π.prob (G.row i) = 0 := by simp [row, π.mass]
@[simp] theorem eval_loss (n : ℕ) (b : G.Docket) :
    eval π.prob (G.loss n b) = risk π (G.instructions b n) [] G.start := by
  simp [loss,risk]
@[simp] theorem eval_yield (T : ℕ) : eval π.prob (G.yieldPoly T) = honestOutput π T := by
  simp [yieldPoly,honestOutput,work]

theorem covers (hs : Safe π δ) (hw : ∀ T : ℕ, N ≤ T → c * T ≤ honestOutput π T) :
    ∀ f ∈ G.tickets δ c N, 0 ≤ eval π.prob f := by
  intro f hf
  cases hf with
  | lower i => simp
  | upper i => simp
  | red n b => simpa using (finite_iff π δ).mp hs n b
  | clean T ht => simpa using hw T ht

/-- Extract normalized rows from the two signed mass tickets. -/
theorem normalize {x : G.Row × G.Move → ℝ}
    (h : ∀ f ∈ G.tickets δ c N, 0 ≤ eval x f) (i : G.Row) : ∑ a, x (i,a) = 1 := by
  have lo := h _ (Margin.lower i)
  have hi := h _ (Margin.upper i)
  simp only [row,map_sub,map_one,map_neg,map_sum,eval_X] at lo hi
  linarith

/-- Each coordinate is a price cut in a maximal extension of the ticket cone. -/
def controller (h : ¬ Portfolio (G.tickets δ c N) (-1)) : G.Protocol where
  prob := Box.readout (Box.completion h)
  nonneg i := (Box.readout_spec (Box.completion_spec h).2 i).1.1
  mass := normalize (Box.quote h)

/-- Alphabet size and controller clock do not enter the extraction argument. -/
theorem realize (h : ¬ Portfolio (G.tickets δ c N) (-1)) :
    Safe (controller h) δ ∧ ∀ T : ℕ, N ≤ T → c * T ≤ honestOutput (controller h) T := by
  refine ⟨(finite_iff _ δ).mpr (fun n b => ?_), fun T hT => ?_⟩
  · have t : 0 ≤ eval (controller h).prob (C δ - G.loss n b) := Box.quote h _ (.red n b)
    simpa using t
  · have t : 0 ≤ eval (controller h).prob (G.yieldPoly T - C (c*T)) := Box.quote h _ (.clean T hT)
    simpa using t

theorem controller_spec (h : ¬ Portfolio (G.tickets δ c N) (-1)) :
    Safe (controller h) δ ∧ Productive (controller h) c :=
  ⟨(realize h).1,eventually_atTop.mpr ⟨N,(realize h).2⟩⟩

theorem rate_iff : c ∈ G.rates δ ↔ ∃ N : ℕ, ¬ Portfolio (G.tickets δ c N) (-1) := by
  constructor
  · rintro ⟨p,hs,hp⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hp
    exact ⟨N,(portfolio_alternative _).mpr ⟨p.prob,p.box,covers p hs hN⟩⟩
  · rintro ⟨N,h⟩; exact ⟨controller h,controller_spec h⟩

theorem Productive.down {p : G.Protocol} {d : ℝ} (h : Productive p c) (hd : d ≤ c) :
    Productive p d := h.mono fun T hT => (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg T)).trans hT

theorem sustainable_iff : Sustainable G δ ↔ G.InformationCondition δ := by
  constructor
  · rintro ⟨p,c,hc,hs,hp⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
    have hu : 1 / ((k:ℝ)+1) ≤ c := (div_le_iff₀' (by positivity)).mpr
      ((div_le_iff₀ hc).mp (hk.le.trans (by linarith)))
    exact ⟨k,rate_iff.mp ⟨p,hs,hp.down hu⟩⟩
  · rintro ⟨k,N,h⟩
    exact ⟨controller h,1 / ((k:ℝ)+1),by positivity, controller_spec h⟩

theorem rates_bounded (G : ConcreteOversightGame) (δ : ℝ) : BddAbove (G.rates δ) := by
  refine ⟨1,?_⟩; rintro c ⟨p,_,hp⟩; exact rate_le_one p hp

theorem rate_le_capacity (h : c ∈ G.rates δ) : c ≤ G.capacity δ :=
  le_csSup (rates_bounded G δ) h

theorem capacity_le_one (G : ConcreteOversightGame) (δ : ℝ) : G.capacity δ ≤ 1 :=
  Real.sSup_le (fun _ ⟨p,_,hp⟩ => rate_le_one p hp) zero_le_one

theorem capacity_exact (G : ConcreteOversightGame) (δ : ℝ) : G.capacity δ = G.ExactCapacity δ := by
  unfold capacity ExactCapacity; congr 1; ext c; exact rate_iff

theorem below_capacity (hc : 0 ≤ c) (h : c < G.ExactCapacity δ) : c ∈ G.rates δ := by
  rw [← capacity_exact, capacity] at h
  have hne : (G.rates δ).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty] at h
    exact h.not_ge hc
  obtain ⟨d,⟨p,hs,hp⟩,hd⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨p,hs,hp.down hd.le⟩

theorem capacity_pos_iff : 0 < G.ExactCapacity δ ↔ G.InformationCondition δ := by
  rw [← sustainable_iff]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := below_capacity (half_pos h).le (half_lt_self h)
    exact ⟨p,_,half_pos h,hp⟩
  · rintro ⟨p,c,hc,hs,hp⟩
    rw [← capacity_exact]; exact hc.trans_le (rate_le_capacity ⟨p,hs,hp⟩)

/-- Any controller promising positive output in a failed game faces an actual
finite witness. Red extends that witness to a single infinite strategy. -/
theorem defeat (h : ¬ G.InformationCondition δ) (hc : 0 < c) (hp : Productive π c) :
    ∃ (a : G.Agent) (T : ℕ) (b : G.Docket), G.truncate a T = G.instructions b T ∧
      δ < risk π (G.truncate a T) [] G.start ∧ δ < catastropheProb π a := by
  have hu : ¬ Safe π δ := fun hs => h (sustainable_iff.mp ⟨π,c,hc,hs,hp⟩)
  rw [finite_iff] at hu
  push Not at hu
  obtain ⟨n,b,hb⟩ := hu
  obtain ⟨a,ha⟩ := extend_plan (G.instructions b n)
  have len (f : G.Orders) (k : ℕ) : (G.orders f k).length = k := by
    induction k <;> simp_all only [orders,List.length_nil,List.length_cons]
  unfold instructions at ha; rw [len] at ha
  have u : δ < risk π (G.truncate a n) [] G.start := by rw [ha]; exact hb
  exact ⟨a,n,b,ha,u,u.trans_le (by_deadline π a _)⟩

/-- Exact characterization at all real thresholds, including the boundary. -/
theorem universal_oversight_capacity (G : ConcreteOversightGame) (δ : ℝ) :
    (Sustainable G δ ↔ G.InformationCondition δ) ∧
    G.capacity δ = G.ExactCapacity δ ∧ BddAbove (G.rates δ) ∧
    (∀ c : ℝ, c ∈ G.rates δ ↔ ∃ N : ℕ, ¬ Portfolio (G.tickets δ c N) (-1)) ∧
    (∀ π : G.Protocol, Safe π δ ↔ sSup (range (catastropheProb π)) ≤ δ) :=
  ⟨sustainable_iff,capacity_exact G δ,rates_bounded G δ,fun _ => rate_iff,fun p => worst_iff p δ⟩

end Capacity.ConcreteOversightGame
