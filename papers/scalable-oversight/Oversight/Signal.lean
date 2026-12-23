import Oversight.Experiment
import Oversight.Renyi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Finite clues before post-processing

A clue is drawn from one of two arbitrary finite distributions. A randomized
test maps the clue to a strike decision. The image of an information menu is
exactly its binary law, including degenerate priors and support boundaries.
-/
noncomputable section
namespace Oversight.Signal
open Finset Real

structure Row (I : Type) [Fintype I] where
  w : I → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : ∑ i, w i = 1

abbrev Menu := ∀ (I : Type) [Fintype I], ℝ → Row I → Row I → Prop

variable {I : Type} [Fintype I]

def Row.pass (P : Row I) (f : I → Coin) := ∑ i, (f i).val * P.w i

def negTest (f : I → Coin) (i : I) : Coin :=
  ⟨1-(f i).val,sub_nonneg.mpr (f i).hi,sub_le_self _ (f i).lo⟩

theorem pass_neg (P : Row I) (f : I → Coin) : P.pass (negTest f) = 1-P.pass f := by
  simp only [Row.pass,negTest,one_sub_mul,sum_sub_distrib,P.norm]

theorem pass_pos (P : Row I) (f : I → Coin) : 0 ≤ P.pass f :=
  sum_nonneg fun i _ => mul_nonneg (f i).lo (P.pos i)

def Row.out (P : Row I) (f : I → Coin) : Coin :=
  ⟨P.pass f, pass_pos P f, sub_nonneg.mp ((pass_neg P f) ▸ pass_pos P (negTest f))⟩

def coinRow (a : Coin) : Row Bool where
  w i := if i then a.val else 1-a.val
  pos i := by cases i; exact sub_nonneg.mpr a.hi; exact a.lo
  norm := by simp

def follow (i : Bool) : Coin := if i then .yes else .no

@[simp] theorem follow_pass (a : Coin) : (coinRow a).pass follow = a.val := by
  simp [Row.pass,coinRow,follow]

/-- Existential image, with arbitrary alphabet and randomized response. -/
def image (M : Menu) : Law := fun p a b =>
  ∃ (J : Type) (_ : Fintype J) (P Q : Row J) (f : J → Coin),
    M J p P Q ∧ P.pass f = a ∧ Q.pass f = b

theorem certify {M : Menu} {L : Law}
    (h : ∀ (J : Type) [Fintype J] (p : Coin) (P Q : Row J) (f : J → Coin),
      M J p.val P Q → L p.val (P.pass f) (Q.pass f))
    (r : ∀ p a b : Coin, L p.val a.val b.val → M Bool p.val (coinRow a) (coinRow b))
    (p a b : Coin) : image M p.val a.val b.val ↔ L p.val a.val b.val := by
  constructor
  · rintro ⟨J,_,P,Q,f,hM,ha,hb⟩
    rw [← ha,← hb]; exact h J p P Q f hM
  · exact fun hL => ⟨Bool,inferInstance,coinRow a,coinRow b,follow,r p a b hL,follow_pass _,follow_pass _⟩

/-- Absolute continuity, including output events of probability zero. -/
def AC (P Q : Row I) := ∀ i, Q.w i = 0 → P.w i = 0

theorem AC.pass_zero {P Q : Row I} (h : AC P Q) (f : I → Coin) (hq : Q.pass f = 0) :
    P.pass f = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (f i).lo (Q.pos i))).mp hq
  apply sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (hz i hi) with h'|h'
  · rw [h',zero_mul]
  rw [h i h',mul_zero]

theorem AC.pass_one {P Q : Row I} (h : AC P Q) (f : I → Coin) (hq : Q.pass f = 1) :
    P.pass f = 1 := by
  have h' := h.pass_zero (negTest f) (by rw [pass_neg,hq,sub_self])
  rw [pass_neg] at h'; linarith

def cost (g : ℝ → ℝ) (P Q : Row I) := ∑ i, P.w i * g (P.w i / Q.w i)

theorem cost_coin (g : ℝ → ℝ) (a b : Coin) :
    cost g (coinRow a) (coinRow b) = rowCost g a.val b.val := by
  simp [cost,coinRow,rowCost]

private theorem branch_cost {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) (fun x => x * g x))
    {P Q : Row I} (h : AC P Q) (f : I → Coin) :
    P.pass f * g (P.pass f / Q.pass f) ≤ ∑ i, (f i).val * (P.w i * g (P.w i / Q.w i)) := by
  let w := fun i => (f i).val * Q.w i
  let r := fun i => P.w i / Q.w i
  have hw : ∀ i ∈ univ, 0 ≤ w i := fun i _ => mul_nonneg (f i).lo (Q.pos i)
  have hr : ∀ i ∈ univ, r i ∈ Set.Ici (0:ℝ) := fun i _ => div_nonneg (P.pos i) (Q.pos i)
  have he (i : I) : w i * r i = (f i).val * P.w i := by
    unfold w r
    by_cases h0 : Q.w i = 0
    · simp [h0,h i h0]
    rw [mul_assoc,mul_div_cancel₀ _ h0]
  have h1 : ∑ i, w i * r i = P.pass f := sum_congr rfl (fun i _ => he i)
  have h2 : ∑ i, w i * (r i * g (r i)) = ∑ i, (f i).val * (P.w i * g (P.w i / Q.w i)) := by
    apply sum_congr rfl
    intro i _; rw [← mul_assoc,he,mul_assoc]
  rw [← h2]
  rcases (pass_pos Q f).eq_or_lt with hz|hp
  · have h0 := (sum_eq_zero_iff_of_nonneg hw).mp hz.symm
    rw [h.pass_zero f hz.symm,zero_mul,sum_eq_zero (fun i hi => by rw [h0 i hi,zero_mul])]
  have hj := hg.map_centerMass_le hw hp hr
  simp only [centerMass,smul_eq_mul,Function.comp_apply,h1] at hj
  change (Q.pass f)⁻¹ * P.pass f * g ((Q.pass f)⁻¹ * P.pass f) ≤
    (Q.pass f)⁻¹ * ∑ i, w i * (r i * g (r i)) at hj
  rw [mul_assoc,inv_mul_eq_div (Q.pass f) (P.pass f)] at hj
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp hj

theorem compress {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) (fun x => x * g x))
    {P Q : Row I} (h : AC P Q) (f : I → Coin) :
    rowCost g (P.pass f) (Q.pass f) ≤ cost g P Q := by
  have h' := add_le_add (branch_cost hg h f) (branch_cost hg h (negTest f))
  rw [pass_neg,pass_neg,← sum_add_distrib] at h'
  refine h'.trans_eq (sum_congr rfl ?_)
  intro i _; simp only [negTest]; ring

def pair (g : ℝ → ℝ) (ε : ℝ) : Menu := fun _ _ _ P Q =>
  AC P Q ∧ AC Q P ∧ cost g P Q ≤ ε ∧ cost g Q P ≤ ε

theorem pair_image {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) (fun x => x * g x))
    (ε : ℝ) (p a b : Coin) :
    image (pair g ε) p.val a.val b.val ↔ pairLaw g ε p.val a.val b.val := by
  apply certify _ _ p a b
  · rintro J _ t P Q f ⟨hp,hq,h₁,h₂⟩
    exact ⟨⟨hq.pass_zero f,hp.pass_zero f⟩,⟨hq.pass_one f,hp.pass_one f⟩,
      (compress hg hp f).trans h₁,(compress hg hq f).trans h₂⟩
  · rintro t x y ⟨h₀,h₁,h₂,h₃⟩
    refine ⟨?_,?_,(cost_coin _ _ _).le.trans h₂,(cost_coin _ _ _).le.trans h₃⟩
    · intro i; cases i
      · simp only [coinRow,Bool.false_eq_true,↓reduceIte,sub_eq_zero,eq_comm (a:=(1:ℝ))]; exact h₁.mpr
      · exact h₀.mpr
    · intro i; cases i
      · simp only [coinRow,Bool.false_eq_true,↓reduceIte,sub_eq_zero,eq_comm (a:=(1:ℝ))]; exact h₁.mp
      · exact h₀.mp

theorem kl_image (ε : ℝ) (p a b : Coin) :
    image (pair log ε) p.val a.val b.val ↔ klLaw ε p.val a.val b.val :=
  pair_image convexOn_mul_log _ _ _ _

theorem renyi_image {q : ℝ} (hq : 1 < q) (ε : ℝ) (p a b : Coin) :
    image (pair (fun x => x ^ (q-1)-1) (exp ((q-1)*ε)-1)) p.val a.val b.val ↔
      renyiLaw q ε p.val a.val b.val := by
  apply pair_image
  refine ((convexOn_rpow hq.le).sub (concaveOn_id (convex_Ici 0))).congr ?_
  intro x hx
  change x ^ q - x = x * (x ^ (q-1) - 1)
  rw [mul_sub,mul_one,← rpow_one_add' hx (by linarith),show 1+(q-1) = q by ring]

def mix (p : Coin) (P Q : Row I) : Row I where
  w i := p.avg (P.w i) (Q.w i)
  pos i := by exact add_nonneg (mul_nonneg p.lo (P.pos i)) (mul_nonneg (sub_nonneg.mpr p.hi) (Q.pos i))
  norm := by simp only [Coin.avg,sum_add_distrib,← mul_sum,P.norm,Q.norm]; ring

theorem mix_pass (p : Coin) (P Q : Row I) (f : I → Coin) :
    (mix p P Q).pass f = p.avg (P.pass f) (Q.pass f) := by
  simp only [Row.pass,Coin.avg,mix,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _; ring

def info (p : Coin) (P Q : Row I) := p.avg (cost log P (mix p P Q)) (cost log Q (mix p P Q))

private theorem kl_term (x y : ℝ) (hx : y = 0 → x = 0) :
    x * log (x/y) = x * log x - x * log y := by
  by_cases hz : y = 0
  · simp [hx hz]
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [log_div hx0 hz,mul_sub]

theorem info_binary (p a b : Coin) : info p (coinRow a) (coinRow b) = mutualInfo p.val a.val b.val := by
  let m := p.avg a.val b.val
  have h : mix p (coinRow a) (coinRow b) = coinRow ⟨m,(p.between a.mem b.mem).1,(p.between a.mem b.mem).2⟩ := by
    suffices (mix p (coinRow a) (coinRow b)).w = (coinRow ⟨m,(p.between a.mem b.mem).1,
      (p.between a.mem b.mem).2⟩).w from by
      generalize mix p (coinRow a) (coinRow b) = P at *
      cases P; congr
    funext i; cases i <;> simp [mix,coinRow,m,Coin.avg]; ring
  unfold info
  rw [h,cost_coin,cost_coin]
  rcases p.lo.eq_or_lt with hp|hp
  · simp [Coin.avg,← hp,m,mutualInfo,rowCost]
  rcases p.hi.eq_or_lt with hp'|hp'
  · simp [Coin.avg,hp',m,mutualInfo,rowCost]
  have hz : m = 0 → a.val = 0 ∧ b.val = 0 := by
    unfold m Coin.avg
    intro hm
    have h' := (add_eq_zero_iff_of_nonneg (mul_nonneg hp.le a.lo)
      (mul_nonneg (sub_nonneg.mpr hp'.le) b.lo)).mp hm
    exact ⟨(mul_eq_zero.mp h'.1).resolve_left hp.ne',(mul_eq_zero.mp h'.2).resolve_left (sub_pos.mpr hp').ne'⟩
  have hu : 1-m = 0 → 1-a.val = 0 ∧ 1-b.val = 0 := by
    intro hm
    have hh : p.avg (1-a.val) (1-b.val) = 0 := by unfold m Coin.avg at *; linarith
    have h' := (add_eq_zero_iff_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr a.hi))
      (mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr b.hi))).mp hh
    exact ⟨(mul_eq_zero.mp h'.1).resolve_left hp.ne',(mul_eq_zero.mp h'.2).resolve_left (sub_pos.mpr hp').ne'⟩
  change p.avg (rowCost log a.val m) (rowCost log b.val m) = _
  rw [rowCost,rowCost,kl_term a.val m (fun h => (hz h).1),kl_term b.val m (fun h => (hz h).2),
    kl_term (1-a.val) (1-m) (fun h => (hu h).1),kl_term (1-b.val) (1-m) (fun h => (hu h).2)]
  simp only [mutualInfo,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog,m,Coin.avg]
  ring

private theorem ac_mix (p : Coin) (hp : 0 < p.val) (hu : p.val < 1) (P Q : Row I) :
    AC P (mix p P Q) ∧ AC Q (mix p P Q) := by
  have h (i) (h : (mix p P Q).w i = 0) : P.w i = 0 ∧ Q.w i = 0 := by
    have hx := (add_eq_zero_iff_of_nonneg (mul_nonneg hp.le (P.pos i))
      (mul_nonneg (sub_nonneg.mpr hu.le) (Q.pos i))).mp h
    exact ⟨(mul_eq_zero.mp hx.1).resolve_left hp.ne',
      (mul_eq_zero.mp hx.2).resolve_left (sub_pos.mpr hu).ne'⟩
  exact ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩

private theorem info_formula (p a b : Coin) :
    p.avg (rowCost log a.val (p.avg a.val b.val)) (rowCost log b.val (p.avg a.val b.val)) =
    mutualInfo p.val a.val b.val := by
  rw [← info_binary]
  unfold info cost
  simp only [rowCost,Fintype.sum_bool,mix,coinRow,↓reduceIte,Bool.false_eq_true]
  rw [show p.avg (1-a.val) (1-b.val) = 1-p.avg a.val b.val by unfold Coin.avg; ring]

/-- MI of a randomized decision is bounded by that of the full finite clue. -/
theorem info_dpi (p : Coin) (P Q : Row I) (f : I → Coin) :
    mutualInfo p.val (P.pass f) (Q.pass f) ≤ info p P Q := by
  have he := info_formula p (P.out f) (Q.out f)
  change p.avg (rowCost log (P.pass f) (p.avg (P.pass f) (Q.pass f)))
    (rowCost log (Q.pass f) (p.avg (P.pass f) (Q.pass f))) = _ at he
  rw [← mix_pass] at he
  refine he.ge.trans (p.avg_le ?_ ?_)
  · intro hp
    rcases p.hi.eq_or_lt with hu|hu
    · apply compress convexOn_mul_log
      intro i h; simpa [mix,Coin.avg,hu] using h
    exact compress convexOn_mul_log (ac_mix p hp hu P Q).1 f
  · intro hu
    rcases p.lo.eq_or_lt with hp|hp
    · apply compress convexOn_mul_log
      intro i h; simpa [mix,Coin.avg,← hp] using h
    exact compress convexOn_mul_log (ac_mix p hp hu P Q).2 f

def information (ε : ℝ) : Menu := fun _ _ p P Q =>
  ∀ x : Coin, x.val = p → info x P Q ≤ ε

theorem mi_image (ε : ℝ) (p a b : Coin) :
    image (information ε) p.val a.val b.val ↔ miLaw ε p.val a.val b.val := by
  apply certify _ _ p a b
  · exact fun _ _ t P Q f h => (info_dpi t P Q f).trans (h t rfl)
  · intro t x y h u hu
    rw [info_binary,hu]; exact h

/-- A fixed observation kernel with no restriction on its randomized response. -/
def fixed (P Q : Row I) : Law := fun _ a b => ∃ f : I → Coin, P.pass f = a ∧ Q.pass f = b

theorem fixed_experiment (P Q : Row I) : Experiment (fixed P Q) := by
  constructor
  · intro p _ b hb
    refine ⟨fun _ => ⟨b,hb.1,hb.2⟩,?_,?_⟩ <;> simp [Row.pass,← mul_sum,P.norm,Q.norm]
  · rintro p _ a _ b _ ⟨f,rfl,rfl⟩ c hc t _
    refine ⟨fun i => ⟨c*(f i).val,mul_nonneg hc.1 (f i).lo,mul_le_one₀ hc.2 (f i).lo (f i).hi⟩,?_,?_⟩ <;>
      simp only [Row.pass,mul_sum,mul_assoc]

end Oversight.Signal
