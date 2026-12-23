import Control.Master

/-! Exact rational comparison. Run `lake env lean --run Bench.lean` from this directory.
The benchmark is outside the library. The tableau knows nothing about sweep laws. -/
namespace Measurement
open Control

abbrev Vec := Array ℚ
abbrev Matrix := Array Vec

structure Pair where
  v : ℚ
  p : Vec
  q : Vec

private def distribution (p : Vec) : Bool := p.sum == 1 && p.all (· ≥ 0)

/-- Same independent test on either output, including actions outside its support. -/
def check (a : Matrix) (x : Pair) : Bool :=
  x.p.size == a.size && a.all (·.size == x.q.size) && distribution x.p && distribution x.q &&
  (Array.range x.q.size).all (fun j => (a.zipWith (fun r w => r[j]! * w) x.p).sum ≥ x.v) &&
  a.all (fun r => (r.zipWith (· * ·) x.q).sum ≤ x.v)

/-- Maximise ∑ z subject to (A + 1)z ≤ 1, z ≥ 0. Slack columns in the final
objective give the other player's dual weights. Smallest-index Bland pivots. -/
def simplex (a : Matrix) : Except String (Pair × Nat) := do
  let m := a.size
  let n := a[0]!.size
  let d := n + m
  let mut basis := (Array.range m).map (n + ·)
  let mut t := a.mapIdx fun i r =>
    r.map (· + 1) ++ (Array.range m).map (fun j => if i == j then (1 : ℚ) else 0) ++ #[1]
  let mut cost : Vec := Array.replicate n (-1) ++ Array.replicate (m+1) 0
  -- Each basis is a subset of the d columns. Exhaustion is an error.
  for k in [:2^d] do
    let some j := cost.findIdx? (· < 0) | do
      let s := cost[d]!
      if s ≤ 0 then throw "nonpositive objective"
      let mut q : Vec := Array.replicate n 0
      for i in [:m] do
        if basis[i]! < n then q := q.set! basis[i]! (t[i]![d]! / s)
      return (⟨1 / s - 1, (cost.extract n d).map (· / s), q⟩, k)
    let mut out := m
    for i in [:m] do
      if t[i]![j]! > 0 then
        if out == m then out := i
        else
          let l := t[i]![d]! * t[out]![j]!
          let r := t[out]![d]! * t[i]![j]!
          if l < r || (l == r && basis[i]! < basis[out]!) then out := i
    if out == m then throw "unbounded tableau"
    let row := t[out]!.map (· / t[out]![j]!)
    let cancel := fun (r : Vec) => r.zipWith (fun x y => x - r[j]! * y) row
    cost := cancel cost
    t := t.mapIdx fun i r => if i == out then row else cancel r
    basis := basis.set! out j
  throw "basis count exhausted"

private def bits (r : ℚ) := max r.num.natAbs.log2 r.den.log2 + 1
private def width (xs : Vec) := xs.foldl (fun b x => max b (bits x)) 0
private def support (xs : Vec) := (xs.filter (· > 0)).size
private def masses {n : Nat} (l : Law ℚ (Fin n)) : Vec :=
  Array.ofFn fun i => l.avg fun j => if i == j then 1 else 0

private def allActions (k : Nat) : Bench (Fin (k+1)) :=
  ⟨0, ((List.finRange k).map Fin.succ).reverse⟩

private lemma covered {k : Nat} (i : Fin (k+1)) : i ∈ (allActions k).all := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))

private def game {m n : Nat} (a : Fin (m+1) → Fin (n+1) → ℚ)
    (h : ∀ i j, a i j ∈ Set.Icc (0 : ℚ) 1) : ControlEnv ℚ where
  Program := Fin (m+1)
  Agent := Fin (n+1)
  charge _ := ⟨0, 0, 0⟩
  score := a
  range := h

private def protocols {m n : Nat} (a : Fin (m+1) → Fin (n+1) → ℚ)
    (h : ∀ i j, a i j ∈ Set.Icc (0 : ℚ) 1) : ProtocolClass (game a h) ⟨⟨0,0,0⟩⟩ where
  Code := Fin (m+1)
  compile := id
  budget _ := ⟨le_rfl, le_rfl, le_rfl⟩
  blue := allActions m
  red := allActions n
  blue_cover i := ⟨i, covered i, fun _ => rfl⟩
  red_cover j := ⟨j, covered j, fun _ => rfl⟩

/-- Share the computed attack between value extraction and reporting. -/
private def solve {m n : Nat} (a : Fin (m+1) → Fin (n+1) → ℚ)
    (h : ∀ i j, a i j ∈ Set.Icc (0 : ℚ) 1) : Pair :=
  let c := protocols a h
  let q := Sweep.attack c
  let v := Sweep.peak a 0 c.blue.rest q
  let p := Sweep.recover a 0 (Sweep.seed c) v c.blue.rest (fun _ => 0) 1
  ⟨v, masses p, masses q⟩

/-- Re-run outside the timer. Every child law of a new mix is retained in the
final frontier, so scanning root biases suffices. Check the length recurrence
against actual lists; count sign tests in the last insertion. -/
private def profile {m n : Nat} (a : Fin (m+1) → Fin (n+1) → ℚ) :
    Except String (Array Nat × Nat × Nat × Nat) := do
  let mut qs := (allActions n).all.map (Law.pure (K := ℚ))
  let mut sizes := #[qs.length]
  let mut pos := 0
  let mut neg := 0
  for rows in (allActions m).rest.tails.reverse do
    let i :: is := rows | continue
    let slope := Sweep.slope a 0 i is
    let old := qs.length
    pos := qs.countP fun q => 0 < slope q
    neg := qs.countP fun q => slope q < 0
    qs := Sweep.crossings slope qs
    unless qs.length == old + pos * neg do throw "incorrect crossing count"
    sizes := sizes.push qs.length
  let w := qs.foldl (fun b q => match q with
    | .pure _ => b
    | .mix t _ _ => max b (bits t.val)) 0
  return (sizes, w, pos, neg)

private def timed {α : Type} (f : Unit → α) : IO (α × Nat × Nat) := do
  -- Sequence the pure computation between IO effects on both sides.
  let thunk ← IO.mkRef f
  let h ← IO.getNumHeartbeats
  let t ← IO.monoNanosNow
  let result ← IO.mkRef ((← thunk.get) ())
  let dt := (← IO.monoNanosNow) - t
  return (← result.get, dt / 1000, (← IO.getNumHeartbeats) - h)

private def run (name : String) (a : Matrix) : IO Unit := do
  let m+1 := a.size | throw <| IO.userError "empty matrix"
  let n+1 := a[0]!.size | throw <| IO.userError "empty row"
  unless a.all (·.size == n+1) do throw <| IO.userError "ragged matrix"
  let score := fun (i : Fin (m+1)) (j : Fin (n+1)) => a[i.val]![j.val]!
  if h : ∀ i j, score i j ∈ Set.Icc (0 : ℚ) 1 then
    let (s, us, hs) ← timed fun _ => solve score h
    let (lp, ul, hl) ← timed fun _ => simplex a
    let (l, k) ← IO.ofExcept lp
    unless check a s && check a l && s.v == l.v do
      throw <| IO.userError s!"{name}: failed comparison, sweep {s.v}, LP {l.v}"
    let (fs, fw, u, v) ← IO.ofExcept (profile score)
    let sw := max (bits s.v) (max (width s.p) (width s.q))
    IO.println s!"{name} {m+1}×{n+1} frontier={fs} last=+{u}/-{v} bits={width a.flatten}/{fw}/{sw} value={s.v}"
    IO.println s!"  sweep support={support s.p}/{support s.q} µs={us} heartbeats={hs} p={s.p} q={s.q}"
    IO.println s!"  LP support={support l.p}/{support l.q} µs={ul} heartbeats={hl} pivots={k} p={l.p} q={l.q}"
  else throw <| IO.userError "entry outside [0,1]"

private def square (n : Nat) (f : Nat → Nat → ℚ) : Matrix :=
  (Array.range n).map fun i => (Array.range n).map (f i)

private def cover (types : Array (List Nat)) : Matrix :=
  let sites := Array.range 5
  let slates := sites.flatMap fun i => (sites.filter (i < ·)).map (i, ·)
  slates.map fun (i,j) => types.map fun t => if t.contains i || t.contains j then 1 else 0

private def balance (a : Matrix) : Matrix :=
  (a.map (·.push 1)).push ((Array.replicate a[0]!.size 1).push 0)

def cases : List (String × Matrix) :=
  let audit := cover #[[0,1], [0,2], [1,2], [3], [4]]
  let diag := [4, 7, 10].map fun n =>
    (s!"sites{n}", square n fun i j => if i == j then 1 / (i+1 : ℚ) else 0)
  let dense := fun n => square n fun i j => (((17*i+29*j+11*i*j+23)%101 : Nat) : ℚ) / 100
  diag ++ [3, 4, 5].map (fun n => (s!"dense{n}", dense n)) ++
    [("reverse5", (dense 5).reverse), ("cover", audit), ("balanced", balance audit)]

end Measurement

def main (args : List String) : IO Unit := do
  let mut count := 0
  for (name, a) in Measurement.cases do
    if args.isEmpty || args.contains name then
      Measurement.run name a
      count := count + 1
  unless args.all (fun arg => Measurement.cases.any (·.1 == arg)) do
    throw <| IO.userError "unknown game"
  IO.println s!"{count} exact comparisons passed"
