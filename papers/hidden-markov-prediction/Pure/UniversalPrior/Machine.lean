import Pure.UniversalPrior.Binary
import Pure.UniversalPrior.Cylinder

/-! A fair work-list implementation. State stores, in order, the lists of
entered, closed and marked nodes. Every command offers a lower bound at x,
and proposes visiting child a. The scheduler visits each command repeatedly. -/
namespace UniversalPrior
abbrev State := List Word × List Word × List Word
abbrev Cmd := Word × ℕ × ℕ
abbrev Offer := Word × ℕ → ℕ × ℕ
def init : State := ([[]], [], [])
def kid (k : ℕ) (x : Word) (a : ℕ) := x ++ bits k a

def prior (k : ℕ) (s : State) (x : Word) (a : ℕ) : Prop :=
  ∀ b < a, kid k x b ∈ s.2.1

def clear (s : State) (x : Word) : Prop := ∀ y ∈ s.2.1, ¬ y <+: x

def stop (A : Offer) (k : ℕ) (s : State) (x : Word) (n : ℕ) : Prop :=
  2 + paid s.2.2 x < val (A (x,n)) ∨ prior k s x (2^k)

def visit (k : ℕ) (s : State) (x : Word) (a : ℕ) : Prop :=
  a < 2^k ∧ prior k s x a ∧ kid k x a ∉ s.1 ∧ clear s (kid k x a)

def charge (k : ℕ) (s : State) (x : Word) (a : ℕ) : Prop :=
  a+1 = 2^k ∧ paid s.2.2 x ≤ 4/(2:ℝ)^k

open Classical in
noncomputable def step (A : Offer) (k : ℕ) (s : State) (c : Cmd) : State :=
  let x := c.1
  let a := c.2.1
  let y := kid k x a
  if x ∈ s.1 then
    if stop A k s x c.2.2 then (s.1, x :: s.2.1, s.2.2)
    else if visit k s x a then
      if charge k s x a then (y :: s.1, y :: s.2.1, y :: s.2.2)
      else (y :: s.1, s.2)
    else s
  else s

noncomputable def run (A : Offer) (k : ℕ) (f : ℕ → Cmd) : ℕ → State
  | 0 => init
  | n+1 => step A k (run A k f n) (f n)
end UniversalPrior
