/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

public import BSG.Solver

@[expose] public section

open ComplexityTheory

namespace Arxiv.«2610.08796»

/-- Can one deterministic polynomial-time algorithm compute an exact Bayes–Nash equilibrium
for every Bayesian simple security game? -/
@[category research open, question, AMS 68 91]
theorem exists_isPolyTime_bayesNash :
    ∃ solve : GameInput → EquilibriumOutput,
      IsPolyTime solve ∧ ∀ (g : GameInput), g.Valid → g.IsBayesNash (solve g) := by
  obtain ⟨solve,hpoly,hspec⟩ := BSG.uniform_solver
  exact ⟨solve,hpoly.bsg_machine,hspec⟩

end Arxiv.«2610.08796»
