module

public import BSG.RecoverSpec

/-! Correct approximate rational solutions by solving nearly tight equations.
The scaled adjugate recurrence uses integer operations throughout. We try every
coefficient and every threshold, checking feasibility on the original system. -/

@[expose] public section
namespace BSG.Correction

abbrev Mat := List (List ℤ)

def atZ (A : Mat) (i j : ℕ) : ℤ := ((A[i]?).getD [])[j]?.getD 0

def tab (n m : ℕ) (f : ℕ → ℕ → ℤ) : Mat :=
  (List.range n).map fun i => (List.range m).map (f i)

def mul (n : ℕ) (C B : Mat) : Mat :=
  tab n n fun i j => ((List.range n).map (fun l => atZ C i l * atZ B l j)).sum

def tr (n : ℕ) (M : Mat) : ℤ := ((List.range n).map fun i => atZ M i i).sum

def step (n : ℕ) (C : Mat) (j : ℕ) (B : Mat) : Mat :=
  let T := mul n C B
  tab n n fun i l => (if i = l then tr n T else 0) - (j+1 : ℤ) * atZ T i l

def adj (n : ℕ) (C : Mat) : ℕ → Mat
  | 0 => tab n n fun i j => if i = j then 1 else 0
  | j+1 => step n C j (adj n C j)

def scale (r : Row) : ℕ := ((r.2 :: r.1).map Rat.den).prod

def row (rs : List Row) (i : ℕ) : Row := rs[i]?.getD ([], 0)

def factor (x : List ℚ) (δ : ℚ) (r : Row) : ℕ :=
  if -δ ≤ r.2 - rowEval r x ∧ r.2 - rowEval r x ≤ δ then scale r else 0

def val (x : List ℚ) (i : ℕ) : ℚ := x[i]?.getD 0

def coeffs (rs : List Row) (x : List ℚ) (δ : ℚ) : Mat :=
  tab rs.length x.length fun i j =>
    let r := row rs i
    ((factor x δ r : ℚ) * val r.1 j).num

def err (rs : List Row) (x : List ℚ) (δ : ℚ) (i : ℕ) : ℚ :=
  let r := row rs i
  factor x δ r * (r.2 - rowEval r x)

def gram (n m : ℕ) (A : Mat) : Mat :=
  tab n n fun i j => ((List.range m).map fun l => atZ A i l * atZ A j l).sum

def candidate (rs : List Row) (x : List ℚ) (δ : ℚ) (j : ℕ) : List ℚ :=
  let n := rs.length
  let A := coeffs rs x δ
  let C := gram n x.length A
  let B := adj n C j
  let t := tr n (mul n C B)
  let z := fun i => ((List.range n).map fun l => (atZ B i l : ℚ) * err rs x δ l).sum
  (List.range x.length).map fun l => val x l + (j+1 : ℚ) / t *
      ((List.range n).map fun i => (atZ A i l : ℚ) * z i).sum

def radius (k : ℕ) (rs : List Row) (i : ℕ) : ℚ :=
  1 / 2 ^ ((Groundwork.len rs + 2) ^ k * i)

def choices (k : ℕ) (rs : List Row) (x : List ℚ) : List (List ℚ) :=
  x :: (List.range (rs.length + 1)).flatMap fun i =>
    (List.range (rs.length + 1)).map (candidate rs x (radius k rs (i+1)))

def run (k : ℕ) (p : List Row × List ℚ) : List ℚ :=
  ((choices k p.1 p.2).filter fun y => p.1.all fun r => decide (rowEval r y ≤ r.2)).headD p.2

end BSG.Correction
