import Pure.UniversalPrior.MuTests
import Pure.UniversalPrior.RareTest

/-! Tests for lower semicomputable semimeasures under a computable source.
The comparison is made in mass units, including on cylinders of source mass zero. -/
namespace UniversalPrior
open Primrec Finset
variable {μ S : Word → ℝ} {α : ℕ → Bool}

theorem Lower.pull {X Y : Type} [Primcodable X] [Primcodable Y] {f : X → ℝ} {g : Y → X}
    (h : Lower f) (hg : Primrec g) : Lower (fun y => f (g y)) := by
  obtain ⟨a,ha,hl,hu⟩ := h
  exact ⟨_,ha.comp ((hg.comp fst).pair snd),fun y => hl (g y),fun y => hu (g y)⟩

/-- Strict comparison of an upper and a lower name, with variable scales. -/
theorem re_scaled {X : Type} [Primcodable X] {u v : X → ℝ} {n m : X → ℕ}
    (hu : Lower (fun z => 1-u z)) (hv : Lower v) (hn : Primrec n) (hm : Primrec m) :
    REPred (fun z => (n z : ℝ) * u z < m z * v z) := by
  classical
  obtain ⟨a,ha,hal,hau⟩ := hu
  obtain ⟨b,hb,hbl,hbu⟩ := hv
  have hw : PrimrecPred (fun z : X × ℕ => Rare.cmp (a (z.1,z.2.unpair.1))
      (b (z.1,z.2.unpair.2)) (n z.1) (m z.1)) :=
    Rare.prim_cmp (ha.comp (fst.pair (fst.comp (unpair.comp snd))))
      (hb.comp (fst.pair (snd.comp (unpair.comp snd)))) (hn.comp fst) (hm.comp fst)
  refine re_iff_prim_witness.mpr ⟨_,hw.decide,?_⟩
  intro z
  simp only [decide_eq_true_eq]
  rw [Rare.cmp_lower (hal z) (hbl z) (hau z) (hbu z)]
  exact ⟨fun ⟨i,j,hij⟩ => ⟨Nat.pair i j, by simpa using hij⟩, fun ⟨k,hk⟩ => ⟨_,_,hk⟩⟩

/-- Compare two variable cylinder masses at computable natural scales, including zero. -/
theorem Source.re_compare {X : Type} [Primcodable X] {x y : X → Word} {n m : X → ℕ}
    (h : Source μ) (hS : Lower S) (hx : Primrec x) (hy : Primrec y) (hn : Primrec n) (hm : Primrec m) :
    REPred (fun z => (n z : ℝ) * μ (x z) < m z * S (y z)) :=
  re_scaled (h.upper.pull hx) (hS.pull hy) hn hm

/-- An upper offer for the source and a lower offer for `S` suffice to
recognize a strict threshold crossing. The level is part of the input. -/
theorem Source.re_threshold (hμ : Source μ) (hS : Lower S) :
    REPred (fun z : ℕ × Word => (2:ℝ)^z.1 * μ z.2 < S z.2) := by
  simpa using hμ.re_compare hS (Primrec.snd (α := ℕ)) snd (prim_pow2.comp fst) (const 1)

/-- A path passing all uniformly enumerable source tests bounds every
lower semicomputable semimeasure by a constant multiple of the source. -/
theorem MuTests.random (h : MuTests μ α) (hμ : Source μ) : MuRandom μ α := by
  intro S hs hl
  let U (j : ℕ) (x : Word) := (2:ℝ)^j * μ x < S x
  have budget (j : ℕ) (F : Finset Word) (hf : IsAntichain List.IsPrefix (F : Set Word))
      (hu : ∀ x ∈ F, U j x) : ∑ x ∈ F, μ x ≤ 1/(2:ℝ)^j := by
    rw [le_div_iff₀' (by positivity), mul_sum]
    exact (sum_le_sum fun x hx => (hu x hx).le).trans (hs.kraft hf)
  obtain ⟨j, hj⟩ := h U (hμ.re_threshold hl) budget
  exact ⟨2^j, by positivity, fun n => le_of_not_gt (hj n)⟩

end UniversalPrior
