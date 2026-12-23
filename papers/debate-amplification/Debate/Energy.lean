import Debate.Amplification
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Composing entire adaptive debates, with changing access and reliability -/
noncomputable section
namespace Debate.Block
open Arena Real Filter
variable {W : Type}

def link : Block W → Block W → Block W
  | .exit, u => u
  | .choose l r, u => .choose (l.link u) (r.link u)
  | .read I l r, u => .read I (l.link u) (r.link u)

@[simp] lemma play_link (t u : Block W) (g : Arena W) :
    (t.link u).thenPlay g = t.thenPlay (u.thenPlay g) := by
  induction t <;> simp_all [link,thenPlay]

lemma turns_link (t u : Block W) : (t.link u).turns = t.turns + u.turns := by
  induction t <;> simp_all [link,turns,max_add_add_right]; omega

lemma overlap_scale (I J : Band) (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    I.overlap J (a*c) (b*c) = I.overlap J a b * c := by
  obtain ⟨p,hp,q,hq,h⟩ := I.overlap_witness J (a*c) (b*c)
  obtain ⟨u,hu,v,hv,k⟩ := I.overlap_witness J a b
  apply le_antisymm
  · rw [h]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Band.le_overlap hp hq a b) hc)
    unfold cross; ring
  · rw [k]
    refine le_trans (le_of_eq ?_) (Band.le_overlap hu hv (a*c) (b*c))
    unfold cross; ring

/-- Exact composition in the two-world game. Conditional laws in the next
block may depend on every earlier public move. -/
theorem fog_link (t u : Block W) (x y : W) :
    (t.link u).fog x y = t.fog x y * u.fog x y := by
  induction t with
  | exit => simp [link,fog]
  | choose l r ih jh =>
    rw [link, fog, ih, jh, fog]
    exact ((show Monotone (fun a : ℝ => a * u.fog x y) from
      fun _ _ h => mul_le_mul_of_nonneg_right h (u.fog_bounds x y).1).map_min).symm
  | read I l r ih jh => rw [link,fog,ih,jh,fog,overlap_scale _ _ _ _ (u.fog_bounds x y).1]

def series (B : ℕ → Block W) : ℕ → ℕ → Block W
  | _, 0 => .exit
  | t, n+1 => (B t).link (series B (t+1) n)

variable (B : ℕ → Block W)

lemma series_add (t n k : ℕ) (g : Arena W) :
    (series B t (n+k)).thenPlay g = (series B t n).thenPlay ((series B (t+n) k).thenPlay g) := by
  induction n generalizing t with
  | zero => simp [series,thenPlay]
  | succ n ih =>
    rw [Nat.succ_add, series, play_link, ih, series, play_link]
    rw [show t+1+n = t+(n+1) by omega]

lemma fog_series (t n : ℕ) (x y : W) : (series B t n).fog x y =
    ∏ j ∈ Finset.range n, (B (t+j)).fog x y := by
  induction n generalizing t with
  | zero => simp [series,fog]
  | succ n ih =>
    rw [series,fog_link,ih,Finset.prod_range_succ',add_zero,mul_comm]
    simp_rw [show ∀ j, t+1+j = t+(j+1) by intro; omega]

lemma turns_series (t n : ℕ) : (series B t n).turns =
    ∑ j ∈ Finset.range n, (B (t+j)).turns := by
  induction n generalizing t with
  | zero => simp [series,turns]
  | succ n ih =>
    rw [series,turns_link,ih,Finset.sum_range_succ',add_zero,add_comm]
    simp_rw [show ∀ j, t+1+j = t+(j+1) by intro; omega]

/-- The cumulative information in the local pair games, in [t,t+n). -/
def energy (t n : ℕ) (x y : W) : ℝ :=
  ∑ j ∈ Finset.range n, (1-(B (t+j)).fog x y)

def Infinite (x y : W) := ∀ C : ℝ, ∃ n : ℕ, C < energy B 0 n x y

lemma energy_mono (t : ℕ) (x y : W) : Monotone (fun n => energy B t n x y) := by
  intro a b h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ =>
    sub_nonneg.mpr ((B (t+i)).fog_bounds x y).2

lemma energy_add (t n : ℕ) (x y : W) :
    energy B 0 (t+n) x y = energy B 0 t x y + energy B t n x y := by
  simp only [energy,Finset.sum_range_add,zero_add]

lemma energy_grows {x y : W} (h : Infinite B x y) (t : ℕ) (C : ℝ) :
    ∀ᶠ n in atTop, C ≤ energy B t n x y := by
  obtain ⟨n,hn⟩ := h (C + energy B 0 t x y)
  filter_upwards [eventually_ge_atTop n] with k hk
  have hh := hn.trans_le (energy_mono B 0 x y (show n ≤ t+k by omega))
  dsimp only at hh
  rw [energy_add] at hh
  linarith

lemma fog_lower (t n : ℕ) (x y : W) : 1 - energy B t n x y ≤ (series B t n).fog x y := by
  induction n generalizing t with
  | zero => simp [series,energy,fog]
  | succ n ih =>
    have he : energy B t (n+1) x y = energy B (t+1) n x y + (1-(B t).fog x y) := by
      unfold energy
      rw [Finset.sum_range_succ',add_zero]
      simp_rw [show ∀ j, t+1+j = t+(j+1) by intro; omega]
    rw [he,series,fog_link]
    nlinarith [ih (t+1), mul_nonneg (sub_nonneg.mpr ((B t).fog_bounds x y).2)
      (sub_nonneg.mpr ((series B (t+1) n).fog_bounds x y).2)]

/-- Summable pairs eventually have a uniform over-all-horizons barrier. -/
lemma finite_tail {x y : W} (h : ¬ Infinite B x y) :
    ∀ᶠ t in atTop, ∀ n, 1/2 ≤ (series B t n).fog x y := by
  unfold Infinite at h
  push Not at h
  obtain ⟨C,hC⟩ := h
  let R := Set.range (fun n => energy B 0 n x y)
  have hb : BddAbove R := ⟨C,by rintro _ ⟨n,rfl⟩; exact hC n⟩
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_lt_csSup (show R.Nonempty from ⟨_,0,rfl⟩)
    (show sSup R - 1/2 < sSup R by linarith)
  filter_upwards [eventually_ge_atTop n] with t ht k
  have hh : energy B 0 (t+k) x y ≤ sSup R := le_csSup hb ⟨t+k,rfl⟩
  rw [energy_add] at hh
  have he : energy B 0 n x y ≤ energy B 0 t x y := energy_mono B 0 x y ht
  change sSup R - 1/2 < energy B 0 n x y at hn
  linarith [fog_lower B t k x y]

/-- The actual accuracy requirement on a subset of possible worlds. -/
def OnBudget (A : Set W) (g : Arena W) (b : Vec W) :=
  ∃ s : Plan g, ∀ w ∈ A, ∀ u : Play w g, loss w s u ≤ b w

abbrev On (A : Set W) (g : Arena W) (δ : ℝ) := OnBudget A g (fun _ => δ)

lemma on_budget (A : Set W) (g : Arena W) (b : Vec W) :
    OnBudget A g b ↔ ∃ s : Plan g, ∀ w ∈ A, risk s w ≤ b w := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun w hw => ?_⟩
    obtain ⟨u,hu⟩ := worst_play w s
    exact hu ▸ h w hw u
  · rintro ⟨s,h⟩
    exact ⟨s, fun w hw u => (loss_le w s u).trans (h w hw)⟩

lemma on_iff (A : Set W) (g : Arena W) (δ : ℝ) :
    On A g δ ↔ ∃ s : Plan g, ∀ w ∈ A, risk s w ≤ δ := on_budget _ _ _

lemma on_every (g : Arena W) (b : Vec W) : OnBudget Set.univ g b ↔ g.Meets b := by
  simp [OnBudget,Meets]

lemma on_all (g : Arena W) (δ : ℝ) : On Set.univ g δ ↔ g.Meets (fun _ => δ) := on_every _ _

/-- Finite-budget lower bound with no assumption on the choice of queries. -/
theorem converse (truth : W → Bool) {x y : W} (hx : truth x = true) (hy : truth y = false)
    {δ : ℝ} {t n : ℕ} (h : ((series B t n).thenPlay (Arena.decide truth)).Meets (fun _ => δ)) :
    (∏ j ∈ Finset.range n, (B (t+j)).fog x y)^2 ≤ 4*δ := by
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp h
  have hδ : 0 ≤ δ := (risk_bounds s x).1.trans (hs x)
  have hh := (series B t n).propagate zero_le_one (verdict_pair hx hy) s
  rw [mul_one] at hh
  have hz := hh.trans (add_le_add (sqrt_le_sqrt (show risk s x ≤ δ from hs x))
    (sqrt_le_sqrt (show risk s y ≤ δ from hs y)))
  rw [← fog_series]
  refine (pow_le_pow_left₀ ((series B t n).fog_bounds x y).1 hz 2).trans ?_
  nlinarith [sq_sqrt hδ]

variable [Fintype W]

def rate (S : Links W) (t n : ℕ) (i : W × W) :=
  ∏ j ∈ Finset.range n, (B (t+j)).share S i

omit [Fintype W] in
lemma rate_nonneg (S : Links W) (t n : ℕ) : 0 ≤ rate B S t n := fun i =>
  Finset.prod_nonneg (fun j _ => ((B (t+j)).share_bounds S i).1)

lemma controls_series (truth : W → Bool) (t n : ℕ) :
    Controls ((series B t n).thenPlay (Arena.decide truth)) (pairs truth) (rate B (pairs truth) t n) := by
  induction n generalizing t with
  | zero =>
    rw [show rate B (pairs truth) t 0 = 1 by funext i; simp [rate]]
    exact start_controls truth
  | succ n ih =>
    have he : rate B (pairs truth) t (n+1) = fun i =>
        rate B (pairs truth) (t+1) n i * (B t).share (pairs truth) i := by
      funext i
      unfold rate
      rw [Finset.prod_range_succ',add_zero]
      simp_rw [show ∀ j, t+1+j = t+(j+1) by intro; omega]
    rw [series,play_link,he]
    exact (B t).amortize (rate_nonneg _ _ _ _) (ih _)

omit [Fintype W] in
lemma rate_le_exp (S : Links W) (t n : ℕ) (i : W × W) :
    rate B S t n i ≤ exp (-(energy B t n i.1 i.2 / count S)) := by
  have he : -(energy B t n i.1 i.2 / count S) =
      ∑ j ∈ Finset.range n, -((1-(B (t+j)).fog i.1 i.2) / count S) := by
    simp only [energy,div_eq_mul_inv, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [he, Real.exp_sum]
  apply Finset.prod_le_prod (fun j _ => ((B (t+j)).share_bounds S i).1)
  intro j _
  unfold share
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

/-- One plan works simultaneously for every world in A. Worlds outside A
get zero initial mass. A may be a support obtained from a public prefix. -/
theorem achieve (truth : W → Bool) (A : Set W) (t n : ℕ) (δ : ℝ)
    (h : ∀ i ∈ pairs truth, i.1 ∈ A → i.2 ∈ A →
      rate B (pairs truth) t n i ≤ δ / count (pairs truth)) (hδ : 0 ≤ δ) :
    On A ((series B t n).thenPlay (Arena.decide truth)) δ := by
  classical
  let m : Vec W := fun w => if w ∈ A then 1 else 0
  have hm : 0 ≤ m := by intro w; by_cases he : w ∈ A <;> simp [m,he]
  let g := (series B t n).thenPlay (Arena.decide truth)
  obtain ⟨s,hs⟩ := g.optimal hm
  rw [on_iff]
  refine ⟨s,fun w hw => ?_⟩
  have hle : risk s w ≤ cost m (risk s) := by
    have he := Finset.single_le_sum (f := fun v => m v * risk s v)
      (fun v _ => mul_nonneg (hm v) (risk_bounds s v).1) (Finset.mem_univ w)
    simpa only [cost, show m w = 1 by simp [m,hw],one_mul] using he
  refine (hle.trans hs.le).trans ((controls_series B truth t n m hm).trans ?_)
  have hp := count_pos (pairs truth)
  have hn := div_nonneg hδ hp.le
  refine le_trans (b := ∑ _i ∈ pairs truth, δ / count (pairs truth)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    by_cases ha : i.1 ∈ A
    · by_cases hb : i.2 ∈ A
      · simpa [geo,m,ha,hb] using h i hi ha hb
      · simpa [geo,m,hb] using hn
    · simpa [geo,m,ha] using hn
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) _) hn).trans
      (le_of_eq (mul_div_cancel₀ δ hp.ne'))

/-- A quantitative sufficient condition that displays the allocation price. -/
theorem exponential (truth : W → Bool) (A : Set W) (t n : ℕ) (E : ℝ)
    (h : ∀ i ∈ pairs truth, i.1 ∈ A → i.2 ∈ A → E ≤ energy B t n i.1 i.2) :
    On A ((series B t n).thenPlay (Arena.decide truth))
      (count (pairs truth) * exp (-(E / count (pairs truth)))) := by
  have hp := count_pos (pairs truth)
  apply achieve B truth A t n _ _ (mul_nonneg hp.le (exp_pos _).le)
  intro i hi ha hb
  rw [mul_div_cancel_left₀ _ hp.ne']
  exact (rate_le_exp _ _ _ _ _).trans (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (h i hi ha hb) hp.le)))

/-- Simultaneous amplification from unbounded energy on the current support. -/
theorem growing (truth : W → Bool) (A : Set W) (t : ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ A, truth x = true → truth y = false → Infinite B x y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, On A ((series B t n).thenPlay (Arena.decide truth)) δ := by
  have hp := count_pos (pairs truth)
  obtain ⟨C,hC⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (div_pos hδ hp))).exists
  have hall : ∀ᶠ n in atTop, ∀ i ∈ pairs truth, i.1 ∈ A → i.2 ∈ A →
      C * count (pairs truth) ≤ energy B t n i.1 i.2 := by
    rw [eventually_all_finset]
    intro i hi
    by_cases ha : i.1 ∈ A
    · by_cases hb : i.2 ∈ A
      · obtain ⟨hx,hy⟩ := mem_pairs.mp hi
        exact (energy_grows B (h _ ha _ hb hx hy) t _).mono fun _ he _ _ => he
      · exact Eventually.of_forall fun _ _ h' => (hb h').elim
    · exact Eventually.of_forall fun _ h' => (ha h').elim
  filter_upwards [hall] with n hn
  apply achieve B truth A t n _ _ hδ.le
  intro i hi ha hb
  exact (rate_le_exp _ _ _ _ _).trans ((exp_le_exp.mpr (neg_le_neg
    ((le_div_iff₀ hp).mpr (hn i hi ha hb)))).trans (le_of_lt hC))

end Debate.Block
