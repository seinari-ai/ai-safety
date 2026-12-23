module

public import BSG.AuctionWalk
public import BSG.RatBounds
public import BSG.RecoverPolyLoop
public import Mathlib.Data.Rat.Lemmas

/-! A bid is indexed by its position, so identical bids have distinct flows. Each
buyer may increase a cheapest strictly available bid; a site may displace a
positive bid at its quota. The path update is simultaneous. -/

@[expose] public section
namespace BSG.Auction
open Groundwork

abbrev Flow := List ℚ
abbrev Input := AuctionInput
variable {α β : Type}

def val (f : Flow) (k : ℕ) := f.getD k 0

def indices (l : List α) := List.range l.length

def tab (l : List α) (g : ℕ → β) := (indices l).map g

theorem get_tab {l : List α} {k : ℕ} (h : k < l.length) (g : ℕ → β) (d : β) :
    (tab l g).getD k d = g k := by
  have hr : k < (List.range l.length).length := by simpa using h
  simp [tab, indices, List.getD, List.getElem?_eq_getElem hr]

theorem get_val {l : List α} {k : ℕ} (h : k < l.length) (g : ℕ → ℚ) :
    val (tab l g) k = g k := get_tab h g 0

variable (a : Input)

def bid (k : ℕ) : Bid := a.2.2.getD k (0, 0, 0, 0)
abbrev buyer (k : ℕ) := (bid a k).1
abbrev site (k : ℕ) := (bid a k).2.1
abbrev cost (k : ℕ) := (bid a k).2.2.1
abbrev quota (k : ℕ) := (bid a k).2.2.2
abbrev ids := indices a.2.2
abbrev ix := Finset.range a.2.2.length
abbrev demand := val a.1

def denoms := ((a.1 ++ a.2.2.map fun b => b.2.2.2).map Rat.den).prod

variable (f : Flow)

def margin (key : ℕ → ℕ) (i : ℕ) : ℚ :=
  (tab a.2.2 fun k => if key k = i then val f k else 0).sum

abbrev spent := margin a f (buyer a)
abbrev used := margin a f (site a)

def cells (i j : ℕ) : ℚ :=
  (tab a.2.2 fun k => if buyer a k = i ∧ site a k = j then val f k else 0).sum

def output : MatrixQ := tab a.1 fun i => tab a.2.1 (cells a f i)

def lacking := (indices a.1).filter fun i => decide (spent a f i < demand a i)

def first := (lacking a f).headD 0

abbrev Free (k : ℕ) := used a f (site a k) < quota a k
abbrev Tight (k : ℕ) := used a f (site a k) = quota a k ∧ 0 < val f k

def Best (k : ℕ) : Prop := ∀ c ∈ ix a, buyer a c = buyer a k → Free a f c → cost a k ≤ cost a c

def allowed := (ids a).filter fun k =>
  (decide (Free a f k) && (ids a).all fun c =>
    decide (buyer a c ≠ buyer a k ∨ ¬Free a f c ∨ cost a k ≤ cost a c)) || decide (Tight a f k)

/-- Buyers are tagged false and sites true. Free bids point from buyer to site. -/
def srcV (k : ℕ) : Vertex := if Free a f k then (false, buyer a k) else (true, site a k)
def dstV (k : ℕ) : Vertex := if Free a f k then (true, site a k) else (false, buyer a k)

def walk := route (allowed a f) (srcV a f) (dstV a f) (false, first a f)
abbrev path := (walk a f).1
abbrev openEnd := (walk a f).2.1
abbrev lastSite := (walk a f).2.2

/-- The three stopping events: a filled buyer, a newly binding quota, a cleared bid. -/
def limits : List ℚ :=
  (if openEnd a f then
     (demand a (first a f) - spent a f (first a f)) ::
       (((ids a).filter fun k => decide (site a k = lastSite a f ∧ Free a f k)).map
         fun k => quota a k - used a f (site a k))
   else []) ++ ((path a f).filter fun k => decide (¬Free a f k)).map (val f)

def least (l : List ℚ) := (l.filter fun x => l.all fun y => decide (x ≤ y)).headD 0

def diff (k : ℕ) := if k ∈ path a f then
    if Free a f k then least (limits a f) else -least (limits a f) else 0

def augment := tab a.2.2 fun k => val f k + diff a f k

/-- Clip malformed computations at an input-dependent word bound. Valid flows
fit because their denominators divide `denoms` and their values are in [0,1]. -/
def bound := a.2.2.length * (2 * len (denoms a) + 7) + 2

def step := if (lacking a f).length = 0 then f else
  if len (augment a f) ≤ bound a then augment a f else []

def fuel := a.1.length + 2 * a.2.2.length

def run : ℕ → Flow
  | 0 => []
  | n+1 => step a (run n)

def solve := output a (run a (fuel a))

variable {a f} {k : ℕ}

theorem tab_sum (a : Input) (g : ℕ → ℚ) : (tab a.2.2 g).sum = ∑ k ∈ ix a, g k := by
  rw [tab, indices, ← List.sum_toFinset g List.nodup_range, List.toFinset_range]

theorem margin_sum (a : Input) (f : Flow) (key : ℕ → ℕ) (i : ℕ) :
    margin a f key i = ∑ k ∈ ix a, if key k = i then val f k else 0 := tab_sum a _

theorem bid_mem (hk : k ∈ ix a) : bid a k ∈ a.2.2 := by
  rw [bid, List.getD, List.getElem?_eq_getElem (Finset.mem_range.mp hk)]
  exact List.getElem_mem _

theorem bid_index {b : Bid} (hb : b ∈ a.2.2) : ∃ k ∈ ix a, bid a k = b := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
  exact ⟨k, Finset.mem_range.mpr hk, by simp [bid, List.getD, List.getElem?_eq_getElem hk]⟩

theorem demand_eq (a : Input) (i : Fin a.1.length) : demand a i = a.1.get i := by
  simp [demand, val, List.getD]

@[simp] theorem mem_ids : k ∈ ids a ↔ k ∈ ix a := by simp [ids, indices, ix]

theorem mem_lacking : k ∈ lacking a f ↔ k < a.1.length ∧ spent a f k < demand a k := by
  simp [lacking, indices]

theorem mem_allowed : k ∈ allowed a f ↔ k ∈ ix a ∧ ((Free a f k ∧ Best a f k) ∨ Tight a f k) := by
  simp only [allowed, List.mem_filter, mem_ids, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Best]
  simp only [or_iff_not_imp_left, not_not]

theorem least_spec {l : List ℚ} (h : l ≠ []) : least l ∈ l ∧ ∀ x ∈ l, least l ≤ x := by
  have hn : l.toFinset.Nonempty := by simpa using h
  obtain ⟨x, hx, hmin⟩ := l.toFinset.exists_min_image id hn
  have hm : x ∈ l.filter (fun x => l.all fun y => decide (x ≤ y)) := by
    simpa only [List.mem_filter, List.all_eq_true, decide_eq_true_eq, List.mem_toFinset, id] using
      And.intro hx hmin
  have ht := mem_headD (List.ne_nil_of_mem hm) 0
  exact ⟨(List.mem_filter.mp ht).1, fun y hy =>
    of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp ht).2 y hy)⟩

end BSG.Auction
