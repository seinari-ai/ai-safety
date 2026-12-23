import Pure.UniversalPrior.HiddenRank
import Pure.UniversalPrior.HiddenLevels

/-! The rank cut restricted to a promised range of sink counts. -/
namespace UniversalPrior.Hidden
open Primrec Atomless
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : ℕ → Chain S)

theorem budget_interval (N K : ℕ → ℕ) (A : ℕ → Prop) (hr : REPred (fun z : ℕ × ℕ =>
    z.2 < 2 * (N z.1 - K z.1) + if A z.1 then 1 else 0))
    {a b : ℕ → ℕ} (hn : Computable N) (hb : Computable b) (h : ∀ x, a x ≤ K x ∧ K x ≤ b x) :
    Budget (fun x => 2 * (b x-a x) + 1) A := by
  let d := fun x => 2 * (N x - b x)
  let r := fun x => 2 * (N x - K x) + if A x then 1 else 0
  have hd : Computable d := nat_mul.to_comp.comp (Computable.const 2) (nat_sub.to_comp.comp hn hb)
  have p := hr.comp (Computable.fst.pair (nat_add.to_comp.comp (hd.comp Computable.fst) Computable.snd))
  refine ⟨fun x i => d x + i < r x,p,fun _ _ h => by omega,?_,?_⟩
  · intro x; have := h x; simp only [d,r]; split <;> omega
  intro x; have := h x
  simp only [d,r]; split
  · rename_i ha; exact ⟨fun _ => ⟨N x - K x - (N x - b x),by omega,by omega⟩,fun _ => ha⟩
  · rename_i ha; exact ⟨fun a => (ha a).elim,fun ⟨i,lo,no⟩ => by omega⟩

theorem rank_interval (A : ℕ → Prop) (hr : REPred (fun z : ℕ × ℕ =>
    z.2 < 2 * (Fintype.card S - sinks (c z.1)) + if A z.1 then 1 else 0))
    {a b : ℕ} (h : ∀ x, a ≤ sinks (c x) ∧ sinks (c x) ≤ b) :
    Level (2 * (b-a) + 1) A :=
  budget_interval (fun _ => Fintype.card S) (fun x => sinks (c x)) A hr (a := fun _ => a)
    (Computable.const _) (Computable.const b) h

theorem rank_full (A : ℕ → Prop) (hr : REPred (fun z : ℕ × ℕ =>
    z.2 < 2 * (Fintype.card S - sinks (c z.1)) + if A z.1 then 1 else 0)) :
    Level (2 * Fintype.card S - 1) A := by
  have h := rank_interval c A hr (a := 1) (b := Fintype.card S) (fun x => sinks_bounds (c x))
  have := sinks_bounds (c 0)
  rwa [show 2 * Fintype.card S - 1 = 2 * (Fintype.card S - 1) + 1 by omega]

end UniversalPrior.Hidden
