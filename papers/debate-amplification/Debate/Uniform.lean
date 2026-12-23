import Debate.Spot

/-!
# Exact one-check experiment with unknown persistent coverage

The only hidden data are a claim bit and a fault configuration. Each row
of an incidence matrix specifies the questions which still work. Equal row
and column densities make uniform sampling optimal for *every* downstream
game insensitive to the fault configuration. No prover reports are used.
-/
noncomputable section
namespace Debate.Spot
open Arena Block Finset
variable {d : ℕ} {H : Type} {p e : Coin} {good : H → Word d → Bool}

/-- Cost of an imprecise test, given costs on the correct and wrong branches. -/
def price (r a b : ℝ) := max (avg r a b) a

lemma price_eq (p : Coin) (z : Bool) (a b : ℝ) :
    (Band.biased p z).worst a b = price p (if z then a else b) (if z then b else a) := by
  cases z <;> simp [Band.biased,Band.worst,price,avg,add_comm,max_comm]

lemma law_price (p : Coin) (w : Bool × H) (u : Word d) (z : Bool) (a b : ℝ) :
    ((task good).law p u z w).worst a b = price (if good w.2 u then p.val else 0)
      (if w.1 = z then a else b) (if w.1 = z then b else a) := by
  cases w with | mk t h =>
  cases ht : good h u <;> cases t <;> cases z <;>
    simp [task,Dispute.law,Dispute.oriented,ht,observed,Band.biased,Band.free,Band.worst,avg,price,add_comm,max_comm]

lemma price_ge (p : Coin) (a b : ℝ) : avg p a (max a b) ≤ price p a b := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]; exact le_max_left _ _
  · rw [max_eq_left h,avg_same]; exact le_max_right _ _

/-- A comparison bit available for mathematical pricing, with no hidden
configuration in its law. -/
def comparison (e : Coin) (g : Arena (Bool × H)) := Arena.hear (fun w => Band.biased e w.1) g g

variable {g : Arena (Bool × H)} {b : Bool → ℝ}

lemma implement (hrow : ∀ h, yieldAt good p h = e.val)
    (hs : (comparison e g).Meets (fun w => b w.1)) :
    (((check good).block Prod.fst p).thenPlay g).Meets (fun w => b w.1) := by
  rw [Trial.block_play,meets_iff]
  rw [comparison,meets_iff] at hs
  obtain ⟨s,hs⟩ := hs
  cases s with | follow u v =>
  refine ⟨Trial.route Prod.fst p u v (check good),fun w => ?_⟩
  let a := if w.1 then risk u w else risk v w
  let c := if w.1 then risk v w else risk u w
  have eq : (check good).success Prod.fst p w = e.val := (hit good p w).trans (hrow _)
  apply le_trans (Trial.risk_route _ _ _ _ _ _ (le_max_left a c) ?_ ?_)
  · rw [eq]; exact (price_ge e a c).trans (by simpa only [risk,price_eq] using hs w)
  · dsimp [a,c]; cases w.1 <;> simp
  · dsimp [a,c]; cases w.1 <;> simp

/-- A silent strategy may stop, inspect either orientation of any one
question, or choose arbitrarily among such trees by public randomization.
Its downstream plan can use the entire seed and the answer. -/
inductive Single (good : H → Word d → Bool) (p : Coin) : Block (Bool × H) → Prop where
  | stop : Single good p .exit
  | test (u : Word d) (z : Bool) : Single good p (query ((task good).law p u z))
  | pick {l r} : Single good p l → Single good p r → Single good p (.choose l r)
  | draw {l r} (q : Coin) : Single good p l → Single good p r →
      Single good p (.read (fun _ => Band.fixed q) l r)

lemma Single.access {T : Block (Bool × H)} (h : Single good p T) : (task good).Access p 1 T := by
  induction h with
  | stop => exact .stop
  | test u z => exact .inspect u z .stop .stop
  | pick _ _ ih jh => exact .pick ih jh
  | draw q _ _ ih jh => exact .draw q ih jh

lemma single : Single good p ((check good).block Prod.fst p) := by
  suffices ∀ n (f : Word n → Word d), Single good p
      ((Trial.sample (fun i => .inspect ((task good).oriented (f i) true))).block Prod.fst p) from
    this d id
  intro n
  induction n with
  | zero => intro f; exact .test _ _
  | succ n ih => intro f; exact .draw half (ih (fun i => f (prepend true i))) (ih (fun i => f (prepend false i)))

/-- The continuation may price the two error types and abstention differently,
but it has the same risk for every fault configuration given the claim bit. -/
def Blind (g : Arena (Bool × H)) := ∀ s : Plan g, ∀ z i j, risk s (z,i) = risk s (z,j)

lemma blind_review (c : Bool → Coin) : Blind (Arena.review (W := Bool × H) Prod.fst (fun w => c w.1)) := by
  intro s z i j
  cases s with | mix q u v =>
  cases v; cases u with | mix a l r =>
  cases l; cases r; rfl

variable [Fintype H] [Nonempty H]

def mean (f : H → ℝ) := (∑ h, f h) / Fintype.card H

def spread (v : Vec (Bool × H)) : Vec (Bool × H) := fun w => mean (fun h => v (w.1,h))

lemma mean_mono {f k : H → ℝ} (h : ∀ i, f i ≤ k i) : mean f ≤ mean k :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma mean_constant (a : ℝ) : mean (fun _ : H => a) = a := by
  have hp : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

omit [Nonempty H] in
lemma spread_blend (a c : Vec (Bool × H)) (r : ℝ) :
    spread (blend r a c) = blend r (spread a) (spread c) := by
  funext w
  simp only [blend,spread,mean,avg,sum_add_distrib,← mul_sum]; ring

lemma mean_price (f : H → ℝ) (a c : ℝ) : price (mean f) a c ≤ mean (fun h => price (f h) a c) := by
  have eq : avg (mean f) a c = mean (fun h => avg (f h) a c) := by
    have h : mean (fun _ : H => 1) = 1 := mean_constant _
    conv => lhs; unfold avg; arg 2; arg 1; arg 1; rw [← h]
    simp only [mean,avg,sum_add_distrib,← sum_mul,sum_sub_distrib]; ring
  apply max_le
  · rw [eq]; exact mean_mono fun _ => le_max_left _ _
  · exact (mean_constant (H := H) a).symm.trans_le (mean_mono fun _ => le_max_right _ _)

variable {T : Block (Bool × H)}

/-- Column balance supplies a single least-favorable distribution over
persistent configurations, chosen *before* the question is selected. -/
theorem Single.project (h : Single good p T) (hg : Blind g)
    (hcol : ∀ u, mean (fun i => if good i u then p.val else 0) = e.val)
    (s : Plan (T.thenPlay g)) : (comparison e g).Meets (spread (risk s)) := by
  induction h with
  | stop =>
    revert s; rw [thenPlay]; intro s
    rw [comparison,meets_iff]
    refine ⟨.follow s s,fun w => ?_⟩
    rw [risk]; simp only [Band.worst,avg_same,max_self,spread]
    exact (mean_constant (H := H) (risk s w)).symm.trans_le (mean_mono fun i => (hg s w.1 w.2 i).le)
  | pick _ _ ih jh =>
    revert s; rw [thenPlay]; intro s; cases s with | mix q u v =>
    change (comparison e g).Meets (spread (blend q (risk u) (risk v)))
    rw [spread_blend]; exact Dispute.absorbs q (ih u) (jh v)
  | draw q _ _ ih jh =>
    revert s; rw [thenPlay]; intro s; cases s with | follow u v =>
    have he : risk (.follow (I := fun _ => Band.fixed q) u v) = blend q (risk u) (risk v) := by
      funext w; simp [risk,blend,Band.worst,Band.fixed]
    rw [he,spread_blend]; exact Dispute.absorbs q (ih u) (jh v)
  | test u z =>
    revert s; rw [query,thenPlay,thenPlay]; intro s; cases s with | follow l r =>
    rw [comparison,meets_iff]
    refine ⟨.follow (if z then l else r) (if z then r else l),fun w => ?_⟩
    obtain ⟨t,j⟩ := w
    simp only [risk,price_eq,spread,law_price]
    simp_rw [fun i => hg l t i j,fun i => hg r t i j]
    rw [← hcol u]
    cases z <;> cases t <;> simp only [↓reduceIte,Bool.false_eq_true,Bool.true_eq_false] <;>
      exact mean_price _ _ _

/-- Exact risk region, including unequal false-alarm and referral costs. -/
theorem sharp (hg : Blind g) (hrow : ∀ i, yieldAt good p i = e.val)
    (hcol : ∀ u, mean (fun i => if good i u then p.val else 0) = e.val) {m : ℕ} (hm : d+1 ≤ m) :
    (∃ T, Single good p T ∧ T.turns ≤ m ∧ (T.thenPlay g).Meets (fun w => b w.1)) ↔
      (comparison e g).Meets (fun w => b w.1) := by
  constructor
  · rintro ⟨T,ht,_,hs⟩
    obtain ⟨s,hs⟩ := (meets_iff _ _).mp hs
    obtain ⟨u,hu⟩ := ht.project hg hcol s
    exact ⟨u,fun w v => (hu w v).trans ((mean_mono (fun i => hs (w.1,i))).trans_eq (mean_constant (H := H) (b w.1)))⟩
  · exact fun hs => ⟨_,single,by rw [Trial.block_turns]; exact (turns good).trans hm,implement hrow hs⟩

end Debate.Spot
