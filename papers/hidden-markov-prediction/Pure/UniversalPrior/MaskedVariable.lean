import Pure.UniversalPrior.MaskedProduct
import Pure.UniversalPrior.RawRace

/-! The restart coordinate codes the entire paid history. At a paid word y
retain the exact unused mass in the opposite child. On unsupported inputs
use the neutral factor; every reachable restart has a positive denominator. -/
namespace UniversalPrior.Masked
open Primrec Weak Atomless
open scoped Classical
abbrev Request := ℕ × Round × Word

structure Rates (μ : Word → ℝ) (x : Bool) (cell : ℕ → Word → Word) (row : Word → Prop) where
  next : ℕ → Word → ℕ
  step : Primrec₂ next
  scale : ℕ → ℕ → ℝ
  zero : ∀ i, scale i 0 = 1
  pos : ∀ i k, 0 < scale i k
  rise : ∀ i k y, scale i k ≤ scale i (next k y)
  eff : Lower (fun z : Request => scale z.1 z.2.1.2)
  inv : Lower (fun z : Request => (scale z.1 z.2.1.2)⁻¹)
  balance : ∀ i k y, row y → 0 < μ y →
    scale i (next k y) * μ (y++[!x]) = scale i k * (μ y - μ (cell i y))

private theorem lower_diff {X : Type} [Primcodable X] {f g : X → ℝ}
    (h : Lower f) (k : Lower (fun x => 1-g x)) (hle : ∀ x, g x ≤ f x) : Lower (fun x => f x-g x) := by
  have s := h.add k
  refine LowerCut.lower ?_ (fun x => sub_nonneg.mpr (hle x))
  exact (re_pull s.cut (fst.pair ((prim_qadd.comp (fst.comp snd) (const (1,0))).pair (snd.comp snd)))).of_eq
    fun z => by simp only [val_qadd,show val (1,0) = 1 by simp [val]]; constructor <;> intro h <;> linarith

private def history (k : ℕ) := (@Encodable.decode (List Word) _ k).getD []
private def push (k : ℕ) (y : Word) := Encodable.encode (y :: history k)

private noncomputable def accumulate {μ : Word → ℝ} {x : Bool} {cell : ℕ → Word → Word}
    {row : Word → Prop} (f : ℕ → Word → ℝ) (hf : Lower (fun z : ℕ × Word => f z.1 z.2))
    (hi : Lower (fun z : ℕ × Word => (f z.1 z.2)⁻¹)) (h1 : ∀ i y, 1 ≤ f i y)
    (hb : ∀ i y, row y → 0 < μ y → f i y * μ (y++[!x]) = μ y - μ (cell i y)) :
    Rates μ x cell row := by
  have hh : Primrec history := option_getD.comp Primrec.decode (const [])
  have proj : Primrec (fun z : Request => (z.1,history z.2.1.2)) := fst.pair (hh.comp (snd.comp (fst.comp snd)))
  have hp (i) (l : List Word) : 0 < (l.map (f i)).prod := by
    induction l with
    | nil => simp
    | cons a l ih => exact mul_pos (lt_of_lt_of_le zero_lt_one (h1 i a)) ih
  refine {
    next := push, step := Primrec.encode.comp (list_cons.comp snd (hh.comp fst)),
    scale := fun i k => ((history k).map (f i)).prod,
    zero := fun _ => by
      change ((history (Encodable.encode ([] : List Word))).map _).prod = 1
      simp [history],
    pos := fun i k => hp i _, rise := ?_, eff := (lower_product hf).pull proj,
    inv := ?_, balance := ?_ }
  · intro i k y; simp only [push,history,Encodable.encodek,Option.getD_some,List.map_cons,List.prod_cons]
    exact le_mul_of_one_le_left (hp i _).le (h1 i y)
  · convert (lower_product (f := fun i y => (f i y)⁻¹) hi).pull proj using 1
    funext z
    generalize history z.2.1.2 = l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,mul_comm]
  · intro i k y hr hy
    simp only [push,history,Encodable.encodek,Option.getD_some,List.map_cons,List.prod_cons]
    rw [mul_comm (f i y),mul_assoc,hb i y hr hy]

noncomputable def variableRates (μ : Word → ℝ) (src : Source μ) (support : PrimrecPred (fun y => 0 < μ y))
    (x : Bool) (cell : ℕ → Word → Word) (eff : Primrec₂ cell) (inside : ∀ i y, y++[x] <+: cell i y)
    (row : Word → Prop) (sib_pos : ∀ y, row y → 0 < μ y → 0 < μ (y++[!x])) : Rates μ x cell row := by
  let p (z : ℕ × Word) := 0 < μ (z.2++[!x])
  let a (z : ℕ × Word) := if p z then μ z.2 - μ (cell z.1 z.2) else μ []
  let b (z : ℕ × Word) := if p z then μ (z.2++[!x]) else μ []
  have pe : PrimrecPred p := support.comp (list_concat.comp snd (const _))
  have bp : ∀ z, 0 < b z := by intro z; unfold b; split; assumption; rw [src.root]; norm_num
  have ge : ∀ z, b z ≤ a z := by
    intro z; unfold a b; split
    · have he : μ (z.2++[x]) + μ (z.2++[!x]) = μ z.2 := by cases x <;> simp [src.step,add_comm]
      linarith [semi_below src.semi (inside z.1 z.2)]
    · exact le_rfl
  have ap (z) := (bp z).trans_le (ge z)
  have al : Lower a := Lower.branch pe (lower_diff (src.lower.pull snd) (src.upper.pull eff)
    (fun z => semi_below src.semi ((List.prefix_append z.2 [x]).trans (inside z.1 z.2)))) (src.lower.pull (const []))
  have au : Lower (fun z => 1-a z) := by
    convert Lower.branch pe ((src.upper.pull snd).add (src.lower.pull eff)) (src.upper.pull (const [])) using 1
    funext z; unfold a; split <;> ring
  have bl : Lower b := Lower.branch pe (src.lower.pull (list_concat.comp snd (const _))) (src.lower.pull (const []))
  have bu : Lower (fun z => 1-b z) := by
    convert Lower.branch pe (src.upper.pull (list_concat.comp snd (const (!x)))) (src.upper.pull (const [])) using 1
    funext z; unfold b; split <;> rfl
  refine accumulate (fun i y => a (i,y) / b (i,y)) ?_ ?_ (fun i y => (one_le_div (bp _)).mpr (ge _)) ?_
  · simpa only [div_eq_mul_inv] using al.mul (bu.inv bp)
  · simpa only [inv_div,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm] using bl.mul (au.inv ap)
  · intro i y hr hy
    have e : p (i,y) := sib_pos _ hr hy
    simp only [a,b,e,if_true]; exact div_mul_cancel₀ _ (sib_pos _ hr hy).ne'

#print axioms variableRates
end UniversalPrior.Masked
