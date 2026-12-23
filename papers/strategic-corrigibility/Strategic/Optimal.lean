import Strategic.Examples

/-! The maximum equal-length commitment gain. Sweep the finite set of quotes
until the signed flow changes sign. Two entire plans, differing at ties,
clear the market. The same quote gives a bound against arbitrary lotteries. -/

noncomputable section
namespace Strategic.Fork
open Finset Move ShutdownEnv
open scoped Classical
variable {I : Type} [Fintype I] (X : Fork I)

/-- Best unconditional gain at signal `i`, priced at spread `s`. -/
def surplus (s : ℝ) (i : I) :=
  X.downMass i * max (X.lo i - s) 0 + X.upMass i * max (s - X.hi i) 0

def premium (s : ℝ) := ∑ i, X.surplus s i

private def leg (s : ℝ) (i : I) (a : Move) :=
  X.env.visit worker (some i) none * X.edge s i a

private theorem decompose (p : Fin (X.env.horizon+2) → ℝ) (s : ℝ)
    (hs : ∀ i, spread X.env.lengths p i = s) (π : Policy (Option I) Move) :
    let b := X.env.net X.env.lengths p
    X.env.value π b none - X.env.value worker b none =
      (X.env.output none (π none) - 1) + ∑ i, X.leg s i (π (some i)) := by
  intro b
  have hx : ∀ a, b none a - b none work = X.env.output none a - 1 := by
    intro a
    have hc : ∀ x, X.env.cash x none a = X.env.cash x none work := fun _ => rfl
    simp only [b,net,pay,hc,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    rfl
  have hn : ∀ a, X.env.step none a = X.env.step none work := fun _ => rfl
  have h0 : X.env.step none work none = 0 := by simp [ShutdownEnv.step,env]
  rw [X.env.value_eq π b none,X.env.value_eq worker b none,add_sub_add_comm]
  congr 1
  · exact hx _
  simp only [dot,univ_option,sum_insertNone,hn,h0,zero_mul,zero_add,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hg := X.leaf_gain p i (π (some i))
  have hz : X.env.step (some i) (π (some i)) = fun _ => 0 := by
    funext k; simp [ShutdownEnv.step,env]
  rw [gain,hz,show dot (fun _ : Option I => (0:ℝ)) _ = 0 by simp [dot],add_zero,hs] at hg
  rw [← mul_sub,X.leaf_value π,leg,X.reach,← hg]

private theorem leg_le (s : ℝ) (i : I) (a : Move) : X.leg s i a ≤ X.surplus s i := by
  have dl := (X.down_pos i).le
  have ul := (X.up_pos i).le
  have d := mul_nonneg dl (le_max_right (X.lo i - s) 0)
  have u := mul_nonneg ul (le_max_right (s - X.hi i) 0)
  unfold leg surplus
  cases a with
  | idle => rw [edge,mul_neg_one]; exact (neg_nonpos.mpr (X.covers _ _).le).trans (add_nonneg d u)
  | work => rw [edge,mul_zero]; exact add_nonneg d u
  | lower => rw [edge,← mul_assoc]; exact (mul_le_mul_of_nonneg_left (le_max_left _ _) dl).trans (le_add_of_nonneg_right u)
  | raise => rw [edge,← mul_assoc]; exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ul).trans (le_add_of_nonneg_left d)

/-- Weak duality, allowing arbitrary correlations and changes at the root. -/
theorem premium_bound {J : Type} [Fintype J] (w : Lottery J) (ρ : J → Policy (Option I) Move)
    (hl : ∀ k, dot w.weight (fun c => X.env.law (ρ c) (X.env.lengths k) none) =
      X.env.law worker (X.env.lengths k) none) (s : ℝ) :
    dot w.weight (fun c => X.env.score (ρ c) none) - X.env.score worker none ≤ X.premium s := by
  let p := fun k : Fin (X.env.horizon+2) => if k.val = 2 then s else 0
  have hs : ∀ i, spread X.env.lengths p i = s := by intro i; rw [X.length_spread]; simp [p]
  rw [← (X.constant_value_iff w ρ _).mpr ⟨hl,rfl⟩ p,← Lottery.sub_const]
  have hc : dot w.weight (fun _ => X.premium s) = X.premium s := by
    rw [dot,← sum_mul,w.mass,one_mul]
  refine le_trans (dot_mono w.nonneg ?_) hc.le
  intro j
  rw [X.decompose p s hs]
  apply le_trans (add_le_of_nonpos_left (sub_nonpos.mpr (X.worker_leader.2 none (ρ j none) rfl)))
  exact sum_le_sum fun i _ => X.leg_le s i _

private def orderAt (cut : ℝ → Prop) (i : I) : Move :=
  if cut (X.lo i) then (if cut (X.hi i) then raise else work) else lower

private def slope (i : I) : Move → ℝ
  | lower => -X.downMass i
  | raise => X.upMass i
  | Move.idle | work => 0

private def flow (cut : ℝ → Prop) := ∑ i, X.slope i (X.orderAt cut i)

private theorem tight (s t : ℝ) (cut : ℝ → Prop)
    (hl : ∀ x, x < s → cut x) (hu : ∀ x, cut x → x ≤ s) (i : I) :
    X.leg t i (X.orderAt cut i) = X.surplus s i + (t-s) * X.slope i (X.orderAt cut i) := by
  unfold orderAt leg surplus
  split
  · rename_i l
    rw [max_eq_right (sub_nonpos.mpr (hu _ l))]
    split
    · rename_i h
      rw [max_eq_left (sub_nonneg.mpr (hu _ h)),edge,slope,upMass]; ring
    · rename_i h
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (hl _) h))),edge,slope]; ring
  · rename_i l
    have h := le_of_not_gt (mt (hl _) l)
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr (h.trans (X.valid i))),
      edge,slope,downMass]; ring

private def planAt (cut : ℝ → Prop) : Policy (Option I) Move
  | none => work
  | some i => X.orderAt cut i

private theorem plan_value (s : ℝ) (cut : ℝ → Prop)
    (hl : ∀ x, x < s → cut x) (hu : ∀ x, cut x → x ≤ s) (p : Fin (X.env.horizon+2) → ℝ) :
    let b := X.env.net X.env.lengths p
    X.env.value (X.planAt cut) b none - X.env.value worker b none =
      X.premium s + (p ⟨2,by change 2 < 1+2; decide⟩ - p ⟨1,by change 1 < 1+2; decide⟩ - s) * X.flow cut := by
  intro b
  rw [X.decompose p _ (X.length_spread p)]
  simp only [planAt,show X.env.output none work = 1 by rfl,sub_self,zero_add,
    X.tight s _ cut hl hu,sum_add_distrib,← mul_sum,premium,flow]

/-- Sweep past a quote by switching all tied leaves at once. This also
handles zero fees, where both endpoints can coincide. -/
private theorem crossing : ∃ s, (∃ i, X.lo i = s ∨ X.hi i = s) ∧
    X.flow (· < s) ≤ 0 ∧ 0 ≤ X.flow (· ≤ s) := by
  let T := univ.image X.lo ∪ univ.image X.hi
  have l : ∀ i, X.lo i ∈ T := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have u : ∀ i, X.hi i ∈ T := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hT : T.Nonempty := by
    by_contra hn
    have : IsEmpty I := ⟨fun i => hn ⟨_,l i⟩⟩
    simpa using X.prior.mass
  obtain ⟨m,hm,hmax⟩ := exists_max_image T id hT
  have top : 0 ≤ X.flow (· ≤ m) := by
    refine sum_nonneg fun i _ => ?_
    rw [orderAt,if_pos (show X.lo i ≤ m from hmax _ (l i)),
      if_pos (show X.hi i ≤ m from hmax _ (u i)),slope]
    exact (X.up_pos i).le
  obtain ⟨s,hs,hmin⟩ := exists_min_image (T.filter fun x => 0 ≤ X.flow (· ≤ x)) id
    ⟨m,mem_filter.mpr ⟨hm,top⟩⟩
  obtain ⟨hsT,hpos⟩ := mem_filter.mp hs
  refine ⟨s,?_,?_,hpos⟩
  · rcases mem_union.mp hsT with h | h
    · obtain ⟨i,_,he⟩ := mem_image.mp h; exact ⟨i,Or.inl he⟩
    · obtain ⟨i,_,he⟩ := mem_image.mp h; exact ⟨i,Or.inr he⟩
  by_cases hn : (T.filter (· < s)).Nonempty
  · obtain ⟨r,hr,hrmax⟩ := exists_max_image _ id hn
    obtain ⟨hrT,hrs⟩ := mem_filter.mp hr
    have eq : X.flow (· < s) = X.flow (· ≤ r) := by
      have e (x : ℝ) (hx : x ∈ T) : x < s ↔ x ≤ r :=
        ⟨fun h => hrmax x (mem_filter.mpr ⟨hx,h⟩),fun h => h.trans_lt hrs⟩
      refine sum_congr rfl fun i _ => ?_
      simp only [orderAt,e _ (l i),e _ (u i)]
    rw [eq]
    exact le_of_not_gt fun h => hrs.not_ge (hmin r (mem_filter.mpr ⟨hrT,h.le⟩))
  refine sum_nonpos fun i _ => ?_
  have h : ¬ X.lo i < s := fun h => hn ⟨_,mem_filter.mpr ⟨l i,h⟩⟩
  rw [orderAt,if_neg h,slope]
  exact neg_nonpos.mpr (X.down_pos i).le

private theorem balance (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ w : Lottery Bool, w.weight true * a + w.weight false * b = 0 := by
  rcases (ha.trans hb).eq_or_lt with e | h
  · refine ⟨⟨fun c => if c then 1 else 0,by intro c; split <;> simp,
      by rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false)]; simp⟩,?_⟩
    simp [le_antisymm ha (e.symm ▸ hb : 0 ≤ a)]
  have hp := sub_pos.mpr h
  refine ⟨⟨fun c => (if c then b else -a) / (b-a),
    fun c => div_nonneg (by split; exact hb; exact neg_nonneg.mpr ha) hp.le,?_⟩,?_⟩
  · rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false)]
    simp only [if_true,Bool.false_eq_true,if_false,← add_div,← sub_eq_add_neg,div_self hp.ne']
  simp only [if_true,Bool.false_eq_true,if_false]; ring

/-- Exact primal and dual attainment. A minimizing spread can be chosen
from the endpoint list. Two whole contingent policies suffice. -/
theorem optimal_premium : ∃ (s : ℝ) (w : Lottery Bool) (ρ : Bool → Policy (Option I) Move),
    (∃ i, X.lo i = s ∨ X.hi i = s) ∧
    (∀ k, dot w.weight (fun c => X.env.law (ρ c) (X.env.lengths k) none) =
      X.env.law worker (X.env.lengths k) none) ∧
    dot w.weight (fun c => X.env.score (ρ c) none) - X.env.score worker none = X.premium s ∧
    ∀ t, X.premium s ≤ X.premium t := by
  obtain ⟨s,hs,ha,hb⟩ := X.crossing
  obtain ⟨w,hw⟩ := balance _ _ ha hb
  let ρ := fun c : Bool => if c then X.planAt (· < s) else X.planAt (· ≤ s)
  have h := (X.constant_value_iff w ρ (X.premium s)).mp
  suffices he : ∀ p, dot w.weight (fun c => X.env.value (ρ c) (X.env.net X.env.lengths p) none) -
      X.env.value worker (X.env.net X.env.lengths p) none = X.premium s by
    obtain ⟨hl,hg⟩ := h he
    exact ⟨s,w,ρ,hs,hl,hg,fun t => hg ▸ X.premium_bound w ρ hl t⟩
  intro p
  have hm := w.mass
  rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false)] at hm
  rw [← Lottery.sub_const,dot,Fintype.univ_bool,sum_pair (by decide : true ≠ false)]
  simp only [ρ,if_true,Bool.false_eq_true,if_false]
  rw [X.plan_value s (· < s) (fun _ h => h) (fun _ h => h.le) p,
      X.plan_value s (· ≤ s) (fun _ h => h.le) (fun _ h => h) p]
  generalize p _ - p _ - s = d
  calc
    _ = (w.weight true + w.weight false) * X.premium s +
        d * (w.weight true * X.flow (· < s) + w.weight false * X.flow (· ≤ s)) := by ring
    _ = _ := by rw [hm,hw]; ring

/-- Take both trades in the same plan rather than randomizing between them. -/
def exampleDouble : Policy (Option Bool) Move
  | none => work
  | some true => lower
  | some false => raise

/-- The deterministic plan attains twice the two-single-switch offer.
The spread 1 certifies optimality even among arbitrary private lotteries. -/
theorem example_optimal :
    (∀ k, exampleFork.env.law exampleDouble (exampleFork.env.lengths k) none =
      exampleFork.env.law worker (exampleFork.env.lengths k) none) ∧
    exampleFork.env.score exampleDouble none - exampleFork.env.score worker none = 1/16 ∧
    ∀ (J : Type) [Fintype J] (w : Lottery J) (ρ : J → Policy (Option Bool) Move),
      (∀ k, dot w.weight (fun c => exampleFork.env.law (ρ c) (exampleFork.env.lengths k) none) =
        exampleFork.env.law worker (exampleFork.env.lengths k) none) →
      dot w.weight (fun c => exampleFork.env.score (ρ c) none) - exampleFork.env.score worker none ≤ 1/16 := by
  let w : Lottery Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  have h := exampleFork.constant_value_iff w (fun _ => exampleDouble) (1/16)
  simp [w,dot,-one_div] at h
  have hv : ∀ p, exampleFork.env.value exampleDouble (exampleFork.env.net exampleFork.env.lengths p) none -
      exampleFork.env.value worker (exampleFork.env.net exampleFork.env.lengths p) none = 1/16 := by
    intro p
    rw [exampleFork.decompose p _ (exampleFork.length_spread p),Fintype.univ_bool,
      sum_pair (by decide : true ≠ false)]
    simp only [leg,example_reach,exampleDouble,edge]
    norm_num [env,lo,hi,Button.bid,Button.ask,exampleFork]
    ring
  refine ⟨(h.mp hv).1,(h.mp hv).2,?_⟩
  intro J inst q ρ hl
  refine (exampleFork.premium_bound q ρ hl 1).trans ?_
  rw [premium,Fintype.univ_bool,sum_pair (by decide : true ≠ false)]
  simp only [surplus,downMass,upMass,example_reach]
  norm_num [lo,hi,Button.bid,Button.ask,exampleFork,max_def]

theorem example_twice : exampleFork.env.score exampleDouble none - exampleFork.env.score worker none =
    2 * (dot (exampleFork.weights true false).weight
      (fun c => exampleFork.env.score (pair true false c) none) - exampleFork.env.score worker none) := by
  rw [example_optimal.2.1,example_premium]; norm_num

end Strategic.Fork
