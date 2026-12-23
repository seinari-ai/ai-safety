module

public import BSG.AuctionSpec
public import ToTuring.Lib.List3
public import Mathlib.Data.Finset.Card

/-! A polynomial walk on a finite directed graph. Stop at a sink or extract a cycle
on repetition of an edge. Conservation follows by telescoping any vertex potential. -/

@[expose] public section

namespace BSG.Auction
open Groundwork

abbrev Vertex := Bool × ℕ

variable (src dst : ℕ → Vertex)

inductive Trail : Vertex → List ℕ → Vertex → Prop
  | nil {u} : Trail u [] u
  | cons {e p v} : Trail (dst e) p v → Trail (src e) (e :: p) v

variable {src dst} {u v : Vertex} {p : List ℕ}

theorem Trail.extend (h : Trail src dst u p v) {e} (he : src e = v) :
    Trail src dst u (p ++ [e]) (dst e) := by
  induction h with
  | nil => subst_vars; exact .cons .nil
  | cons _ ih => exact .cons (ih he)

theorem Trail.suffix (h : Trail src dst u p v) {e} (he : e ∈ p) :
    Trail src dst (src e) (p.drop (p.idxOf e)) v := by
  induction h with
  | nil => simp at he
  | @cons a l w hw ih =>
    by_cases ha : a = e
    · subst a; simpa using Trail.cons (e := e) hw
    · simp only [List.idxOf_cons, beq_iff_eq, ha, ite_false, List.drop_succ_cons]
      exact ih ((List.mem_cons.mp he).resolve_left (Ne.symm ha))

theorem Trail.tele (h : Trail src dst u p v) (φ : Vertex → ℚ) :
    (p.map fun e => φ (src e) - φ (dst e)).sum = φ u - φ v := by
  induction h with
  | nil => simp
  | cons _ ih => rw [List.map_cons, List.sum_cons, ih, sub_add_sub_cancel]

theorem mem_headD {α : Type} {l : List α} (h : l ≠ []) (d : α) : l.headD d ∈ l := by
  cases l <;> simp_all

variable (E : List ℕ) (src dst : ℕ → Vertex) (r : Vertex)

def cursor (p : List ℕ) := (p.map dst).reverse.headD r

def choices (p : List ℕ) := E.filter fun e => decide (src e = cursor dst r p)

def stopped (p : List ℕ) := choices E src dst r p = [] ∨ (choices E src dst r p).headD 0 ∈ p

instance (p : List ℕ) : Decidable (stopped E src dst r p) := by unfold stopped; infer_instance

def advance (p : List ℕ) :=
  if stopped E src dst r p then p else p ++ [(choices E src dst r p).headD 0]

def traceEdges := E.foldl (fun p _ => advance E src dst r p) []

/-- Vertices are tagged indices. The result is the edge list, a flag indicating
a sink rather than a cycle, and the index of that sink when present. -/
def route :=
  let p := traceEdges E src dst r
  let c := choices E src dst r p
  if c = [] then (p, true, (cursor dst r p).2) else (p.drop (p.idxOf (c.headD 0)), false, 0)

theorem tracing (l : List ℕ) :
    let p := l.foldl (fun p _ => advance E src dst r p) []
    Trail src dst r p (cursor dst r p) ∧ p ⊆ E ∧ p.Nodup ∧
      (stopped E src dst r p ∨ p.length = l.length) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.nil, by simp, by simp, Or.inr rfl⟩
  | append_singleton l e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    let p := l.foldl (fun p _ => advance E src dst r p) []
    obtain ⟨ht, hE, hd, hl⟩ := ih
    by_cases hs : stopped E src dst r p
    · rw [advance, ite_eq_left hs]; exact ⟨ht, hE, hd, Or.inl hs⟩
    rw [advance, ite_eq_right hs]
    have hn := not_or.mp hs
    let a := (choices E src dst r p).headD 0
    have ha : a ∈ E ∧ src a = cursor dst r p := by
      exact ⟨(List.mem_filter.mp (mem_headD hn.1 0)).1, of_decide_eq_true (List.mem_filter.mp (mem_headD hn.1 0)).2⟩
    refine ⟨?_, ?_, ?_, Or.inr ?_⟩
    · simpa [cursor, a, p] using ht.extend ha.2
    · exact List.append_subset.mpr ⟨hE, fun _ h => (List.mem_singleton.mp h).symm ▸ ha.1⟩
    · exact List.nodup_append.mpr ⟨hd, by simp, fun x hx y hy hxy => hn.2 (by
        rw [hxy, List.mem_singleton.mp hy] at hx; exact hx)⟩
    · simp only [List.length_append, List.length_singleton, hl.resolve_left hs]

/-- Every route is a simple list of allowed edges. It runs to a sink or is a nonempty cycle. -/
theorem route_spec :
    let z := route E src dst r
    let p := z.1
    p ⊆ E ∧ p.Nodup ∧
    ((∃ v : Vertex, z.2 = (true, v.2) ∧ Trail src dst r p v ∧ ∀ e ∈ E, src e ≠ v) ∨
      (z.2.1 = false ∧ p ≠ [] ∧ ∃ v, Trail src dst v p v)) := by
  let p := E.foldl (fun p _ => advance E src dst r p) []
  obtain ⟨ht, hE, hd, hl⟩ := tracing E src dst r E
  have hs : stopped E src dst r p := by
    by_contra hn
    have h := tracing E src dst r (E ++ [0])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, advance, ite_eq_right hn] at h
    have := h.2.2.1.length_le_of_subset h.2.1
    rw [List.length_append, List.length_singleton, hl.resolve_left hn] at this
    omega
  unfold route
  dsimp only
  split
  next he =>
    refine ⟨hE, hd, Or.inl ⟨cursor dst r p, rfl, ht, ?_⟩⟩
    exact fun e he' heq => List.filter_eq_nil_iff.mp he e he' (decide_eq_true heq)
  next he =>
    have hm := Or.resolve_left hs he
    exact ⟨fun _ h => hE (List.drop_subset _ _ h), hd.sublist (List.drop_sublist ..),
      Or.inr ⟨rfl, by rw [Ne, List.drop_eq_nil_iff]; exact not_le.mpr (List.idxOf_lt_length_iff.mpr hm),
        cursor dst r p, by
          have hh : src ((choices E src dst r p).headD 0) = cursor dst r p :=
            of_decide_eq_true (List.mem_filter.mp (mem_headD he 0)).2
          have ha := ht.suffix hm
          rw [hh] at ha
          exact ha⟩⟩

section Complexity
variable {α : Type} [Enc α] {F : α → List ℕ} {s t : α → ℕ → Vertex}
  {start : α → Vertex} {P : α → List ℕ}

theorem poly_choices (hF : PolyT F)
    (hs : PolyT fun p : α × ℕ => s p.1 p.2) (ht : PolyT fun p : α × ℕ => t p.1 p.2)
    (hr : PolyT start) (hp : PolyT P) :
    PolyT fun x => choices (F x) (s x) (t x) (start x) (P x) := by
  have hc : PolyT fun x => cursor (t x) (start x) (P x) := by
    exact (PolyT.map (f := t) ht hp).reverse.headD hr
  exact PolyT.filter (f := fun x e => decide (s x e = cursor (t x) (start x) (P x)))
    (PolyT.decide_eq hs (hc.comp (by fun_prop))) hF

theorem poly_route (hF : PolyT F)
    (hs : PolyT fun p : α × ℕ => s p.1 p.2) (ht : PolyT fun p : α × ℕ => t p.1 p.2)
    (hr : PolyT start) : PolyT fun x => route (F x) (s x) (t x) (start x) := by
  have hp : PolyT fun x => traceEdges (F x) (s x) (t x) (start x) := by
    obtain ⟨b, hb, -, hlen⟩ := hF.len_bound
    refine PolyT.foldl_add (g := fun x p _ => advance (F x) (s x) (t x) (start x) p)
      hF (PolyT.const []) ?_ ⟨fun n => b n + 2, hb.add (PB.const 2), ?_⟩
    · have hc : PolyT fun z : α × List ℕ × ℕ => choices (F z.1) (s z.1) (t z.1) (start z.1) z.2.1 :=
        poly_choices (α := α × List ℕ × ℕ) (F := fun z => F z.1)
          (start := fun z => start z.1) (P := fun z => z.2.1) (s := fun z => s z.1)
          (t := fun z => t z.1) (hF.comp (by fun_prop))
          (hs.comp (g := fun p : (α × List ℕ × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop))
          (ht.comp (g := fun p : (α × List ℕ × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop))
          (hr.comp (by fun_prop)) (by fun_prop)
      have hl : PolyT fun z : α × List ℕ × ℕ => z.2.1 := by fun_prop
      have ha := hc.headD (PolyT.const 0)
      exact PolyT.ite' ((hc.decide_eq (PolyT.const [])).decide_or (ha.decide_mem hl)) hl
        (hl.append (ha.cons' (PolyT.const [])))
    · intro x p e _
      unfold advance
      split
      · omega
      next h =>
        have hm := (List.mem_filter.mp (mem_headD (not_or.mp h).1 0)).1
        have := (len_le_of_mem hm).trans (hlen x)
        have ha := len_append p [(choices (F x) (s x) (t x) (start x) p).headD 0]
        rw [len_cons, len_nil] at ha
        dsimp only
        omega
  have hc := poly_choices (s := s) (t := t) hF hs ht hr hp
  have hv := (PolyT.map (f := t) ht hp).reverse.headD hr
  exact PolyT.ite' (hc.decide_eq (PolyT.const []))
    (hp.prodMk ((PolyT.const true).prodMk hv.snd))
    ((PolyT.drop ((hc.headD (PolyT.const 0)).idxOf hp) hp).prodMk (PolyT.const (false, 0)))

end Complexity
end BSG.Auction
