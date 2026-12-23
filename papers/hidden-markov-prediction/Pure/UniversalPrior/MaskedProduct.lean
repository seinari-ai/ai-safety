import Pure.UniversalPrior.LimitArithmetic
import Pure.UniversalPrior.Weighted
import Pure.UniversalPrior.LowerArithmetic

/-! One common approximation stage suffices for every finite history. -/
namespace UniversalPrior.Masked
open Primrec Filter
open scoped Topology

theorem lower_product {f : ℕ → Word → ℝ} (h : Lower (fun z : ℕ × Word => f z.1 z.2)) :
    Lower (fun z : ℕ × List Word => (z.2.map (f z.1)).prod) := by
  obtain ⟨a,ha,ea⟩ := Oracle.lower_sequence h
  let offer (i n : ℕ) (l : List Word) := l.foldr (fun x r => qmul (a ((i,x),n)) r) (1,0)
  have prim : Primrec (fun z : (ℕ × List Word) × ℕ => offer z.1.1 z.2 z.1.2) :=
    list_foldr (h := fun z (p : Word × ℕ × ℕ) => qmul (a ((z.1.1,p.1),z.2)) p.2)
      (snd.comp fst) (const (1,0)) (prim_qmul.comp
        (ha.comp (((fst.comp (fst.comp fst)).pair (fst.comp snd)).pair (snd.comp fst))) (snd.comp snd))
  have approx (i : ℕ) (l : List Word) : (∀ n, val (offer i n l) ≤ (l.map (f i)).prod) ∧
      Tendsto (fun n => val (offer i n l)) atTop (𝓝 (l.map (f i)).prod) := by
    induction l with
    | nil => simp [offer,val]
    | cons x xs ih =>
      have hx := ea (i,x)
      have eq (n) : val (offer i n (x::xs)) = val (a ((i,x),n)) * val (offer i n xs) := val_qmul _ _
      simp only [eq,List.map_cons,List.prod_cons]
      exact ⟨fun n => mul_le_mul (hx.1 n) (ih.1 n) (val_nonneg _) ((val_nonneg _).trans (hx.1 n)),hx.2.mul ih.2⟩
  exact ⟨_,prim,fun z => (approx z.1 z.2).1,fun z q hq => ((approx z.1 z.2).2.eventually_const_lt hq).exists⟩

#print axioms lower_product
end UniversalPrior.Masked
