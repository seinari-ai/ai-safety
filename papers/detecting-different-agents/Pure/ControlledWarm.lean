import Pure.ControlledSharpCost

/-! Lift an extracted coin test through a fixed number of warm-up rounds.
All realized prefixes count, with their actual probabilities. -/
namespace Controlled.Machine
open Coin Experiment
noncomputable section
variable {A S U : Type} [Fintype S] [Fintype U] {P : Machine A Bool S} {Q : Machine A Bool U}
  {k D : ℕ} {p q : ℝ}

private theorem combine_warm (P : Machine A Bool S) (u : List (A × Bool)) (x₀ : A)
    (e : Bool → Experiment A Bool k) (x y : ℝ)
    (a : ∀ b, P.mass (e b) (u++[(x₀,b)]) = P.law (u++[(x₀,b)]) * x)
    (b : ∀ i, P.elapsed (e i) (u++[(x₀,i)]) = y) :
    P.mass (observe x₀ (e true) (e false)) u = P.law u * x ∧
    P.elapsed (observe x₀ (e true) (e false)) u = 1+y := by
  have h := P.law_step u x₀
  rw [Fintype.sum_bool] at h
  rw [mass_observe,a,a,← add_mul,h,elapsed_observe,b,b]; unfold mix; constructor <;> ring

/-- A policy reaches an extraction region in D rounds on every response
branch. The prelude may depend on the responses. -/
inductive Reaches (G : List (A × Bool) → Prop) : ℕ → List (A × Bool) → Prop
  | done {w} : G w → Reaches G 0 w
  | step {w n} (a : A) : (∀ b, Reaches G n (w++[(a,b)])) → Reaches G (n+1) w

theorem CanExtract.warm {G : List (A × Bool) → Prop} (g : P.CanExtract Q G p q)
    (reach : Reaches G D []) (t : Test Unit Bool k) :
    ∃ e : Experiment A Bool (k+D), P.report e = coined p t ∧ Q.report e = coined q t ∧
      P.expected e = D + tosses p t ∧ Q.expected e = D + tosses q t := by
  have all (j : ℕ) (w : List (A × Bool)) (h : Reaches G j w) :
      ∃ e : Experiment A Bool (k+j), P.mass e w = P.law w * coined p t ∧
        Q.mass e w = Q.law w * coined q t ∧ P.elapsed e w = j + tosses p t ∧ Q.elapsed e w = j + tosses q t := by
    induction h with
    | done h => simpa using g.timed h t
    | @step w j x₀ _ ih =>
      choose e he using ih
      have a := combine_warm P w x₀ e _ _ (fun b => (he b).1) (fun b => (he b).2.2.1)
      have c := combine_warm Q w x₀ e _ _ (fun b => (he b).2.1) (fun b => (he b).2.2.2)
      refine ⟨_,a.1,c.1,?_,?_⟩
      · rw [a.2,Nat.cast_succ]; ring
      · rw [c.2,Nat.cast_succ]; ring
  obtain ⟨e,a,b,c,d⟩ := all D [] reach
  rw [law_nil,one_mul] at a b
  exact ⟨e,a,b,c,d⟩

theorem reach_all [Inhabited A] (g : ∀ w : List (A × Bool), D ≤ w.length → P.Extracts Q w p q) :
    Reaches (fun u : List (A × Bool) => D ≤ u.length) D [] ∧
      P.CanExtract Q (fun u => D ≤ u.length) p q := by
  have reach (j : ℕ) (w : List (A × Bool)) (h : D ≤ w.length+j) :
      Reaches (fun u => D ≤ u.length) j w := by
    induction j generalizing w with
    | zero => exact .done (by simpa using h)
    | succ j ih => exact .step default fun _ => ih _ (by simp; omega)
  refine ⟨reach D [] (by simp),?_⟩
  intro v hv
  obtain ⟨a,x,y,l,r,l',r',hp,hq⟩ := g v hv v (List.prefix_refl _)
  exact ⟨a,x,y,l,r,l',r',hp,hq,fun _ => by simp; omega⟩

theorem warm [Inhabited A] (g : ∀ w : List (A × Bool), D ≤ w.length → P.Extracts Q w p q) (t : Test Unit Bool k) :
    ∃ e : Experiment A Bool (k+D), P.report e = coined p t ∧ Q.report e = coined q t ∧
      P.expected e = D + tosses p t ∧ Q.expected e = D + tosses q t :=
  (reach_all g).2.warm (reach_all g).1 t

#print axioms warm
end
end Controlled.Machine
