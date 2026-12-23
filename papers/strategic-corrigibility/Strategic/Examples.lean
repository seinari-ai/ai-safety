import Strategic.Accounts

/-! A two-order book for every crossed pair, with the exact commitment
premium. The book trades the same unconditional mass in opposite directions,
even when signals have unequal probabilities and the button is biased. -/

noncomputable section
namespace Strategic.Fork
open Finset Move ShutdownEnv
open scoped Classical
variable {I : Type} [Fintype I] (X : Fork I)

theorem leaf_value (π : Policy (Option I) Move) (b : Option I → Move → ℝ) (i : I) :
    X.env.value π b (some i) = b (some i) (π (some i)) := by
  rw [X.env.value_eq]
  simp [dot,ShutdownEnv.step,env]

/-- Every continuation passes the full lottery test after revelation.
The supporting transfer at that time can depend on the observed signal. -/
theorem locally_stable (i : I) {J : Type} [Fintype J] (ρ : J → Policy (Option I) Move) :
    X.env.Stable X.env.lengths worker (some i) ρ := by
  let p := fun k : Fin (X.env.horizon+2) => if k.val = 2 then X.prize i else 0
  have he : spread X.env.lengths p i = X.prize i := by rw [X.length_spread]; simp [p]
  have hm : (X.menu i).Best (X.prize i) (X.prize i) := by
    rw [Button.best_iff,Button.bid,Button.ask]
    exact ⟨sub_le_self _ (div_nonneg (X.menu i).cheapDown (X.menu i).down_pos.le),
      le_add_of_nonneg_right (div_nonneg (X.menu i).cheapUp (X.menu i).up_pos.le)⟩
  apply (X.env.stable_iff ..).mpr
  refine ⟨p,fun j => ?_⟩
  rw [X.leaf_value, X.leaf_value, X.leaf_net, X.leaf_net, he]
  exact sub_le_sub (hm _) le_rfl

def downMass (i : I) := X.env.visit worker (some i) none * (X.menu i).down

def upMass (j : I) := X.env.visit worker (some j) none * (X.menu j).up

theorem down_pos (i : I) : 0 < X.downMass i := mul_pos (X.covers _ _) (X.menu i).down_pos

theorem up_pos (j : I) : 0 < X.upMass j := mul_pos (X.covers _ _) (X.menu j).up_pos

def pair (i j : I) (b : Bool) := if b then switch worker (some i) lower else switch worker (some j) raise

def weights (i j : I) : Lottery Bool where
  weight b := (if b then X.upMass j else X.downMass i) / (X.downMass i + X.upMass j)
  nonneg b := div_nonneg (by split; exact (X.up_pos j).le; exact (X.down_pos i).le)
    (add_pos (X.down_pos i) (X.up_pos j)).le
  mass := by
    rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false)]
    simp only [if_true,Bool.false_eq_true,if_false,← add_div]
    rw [add_comm,div_self (add_pos (X.down_pos i) (X.up_pos j)).ne']

def volume (i j : I) := X.downMass i * X.upMass j / (X.downMass i + X.upMass j)

theorem volume_pos (i j : I) : 0 < X.volume i j :=
  div_pos (mul_pos (X.down_pos i) (X.up_pos j)) (add_pos (X.down_pos i) (X.up_pos j))

/-- Local advantage at the quoted spread, before weighting by reach. -/
def edge (s : ℝ) (i : I) : Move → ℝ
  | Move.idle => -1
  | work => 0
  | lower => (X.menu i).down * (X.lo i - s)
  | raise => (X.menu i).up * (s - X.hi i)

theorem leaf_gain (p : Fin (X.env.horizon+2) → ℝ) (i : I) (a : Move) :
    X.env.gain worker (X.env.net X.env.lengths p) (some i) a =
      X.edge (spread X.env.lengths p i) i a := by
  have h0 : X.env.step (some i) a = fun _ => 0 := by funext k; simp [ShutdownEnv.step,env]
  rw [gain,h0,show dot (fun _ : Option I => (0:ℝ)) _ = 0 by simp [dot],add_zero,X.leaf_value,
    X.leaf_net,X.leaf_net,sub_sub_sub_cancel_right,show worker (some i) = work by rfl]
  cases a with
  | idle => simp only [edge,Button.eu,Button.response,Button.production]; ring
  | work => exact sub_self _
  | lower => rw [Button.lower_gain,edge,lo,Button.bid]; have := (X.menu i).down_pos.ne'; field_simp; ring
  | raise => rw [Button.raise_gain,edge,hi,Button.ask]; have := (X.menu i).up_pos.ne'; field_simp; ring

/-- Exact profit, invariant under arbitrary transfers on the complete length
law. `i` is the signal on which to obstruct; `j` the signal on which to induce. -/
theorem pair_value (i j : I) (p : Fin (X.env.horizon+2) → ℝ) :
    let b := X.env.net X.env.lengths p
    dot (X.weights i j).weight (fun c => X.env.value (pair i j c) b none) -
      X.env.value worker b none = X.volume i j * (X.lo i - X.hi j) := by
  intro b
  unfold b
  rw [← Lottery.sub_const]
  unfold dot
  rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false)]
  simp only [weights,pair,if_true,Bool.false_eq_true,if_false,X.env.switch_value,X.leaf_gain,X.length_spread,edge]
  unfold volume downMass upMass
  ring

/-- A lottery has constant advantage across all length transfers exactly
when it preserves the length law and earns that advantage in task units. -/
theorem constant_value_iff {J : Type} [Fintype J] (w : Lottery J)
    (ρ : J → Policy (Option I) Move) (v : ℝ) :
    (∀ p, dot w.weight (fun c => X.env.value (ρ c) (X.env.net X.env.lengths p) none) -
      X.env.value worker (X.env.net X.env.lengths p) none = v) ↔
    (∀ k, dot w.weight (fun c => X.env.law (ρ c) (X.env.lengths k) none) =
      X.env.law worker (X.env.lengths k) none) ∧
    dot w.weight (fun c => X.env.score (ρ c) none) - X.env.score worker none = v := by
  simp only [X.env.net_value,dot_sub]
  constructor
  · intro h
    have hv := h (fun _ => 0)
    simp [dot] at hv
    refine ⟨fun k => ?_,hv⟩
    have hk := h (fun t => if k = t then 1 else 0)
    simp [dot,ite_mul] at hk ⊢
    linarith only [hk,hv]
  rintro ⟨h,rfl⟩ p
  rw [dot_comm w.weight p (fun c k => X.env.law (ρ c) (X.env.lengths k) none)]
  simp only [h,sub_sub_sub_cancel_right]

theorem pair_score (i j : I) :
    dot (X.weights i j).weight (fun c => X.env.score (pair i j c) none) - X.env.score worker none =
      X.volume i j * (X.lo i - X.hi j) :=
  ((X.constant_value_iff _ _ _).mp (X.pair_value i j)).2

theorem pair_law (i j : I) (k : Fin (X.env.horizon+2)) :
    dot (X.weights i j).weight (fun c => X.env.law (pair i j c) (X.env.lengths k) none) =
      X.env.law worker (X.env.lengths k) none :=
  ((X.constant_value_iff _ _ _).mp (X.pair_value i j)).1 k

/-- A two-entry private lottery suffices for *every* failure on a fork.
Conversely any profitable such trade rules out every joint policy. -/
theorem crossed_book_iff : (¬∃ π, X.env.Joint X.env.lengths π) ↔
    ∃ i j, i ≠ j ∧ X.env.outcome X.env.lengths worker none <
      X.env.lotteryOutcome X.env.lengths (X.weights i j) (pair i j) none := by
  rw [X.lengths_iff]
  constructor
  · intro bad
    obtain ⟨i,j,h⟩ := (show ∃ i j, X.hi j < X.lo i by simpa only [not_forall,not_le] using bad)
    refine ⟨i,j,fun e => ?_,(Outcome.lt_iff ..).mpr ⟨funext (fun k => (X.pair_law i j k).symm),?_⟩⟩
    · subst j; exact (X.valid i).not_gt h
    exact sub_pos.mp ((X.pair_score i j).symm ▸ mul_pos (X.volume_pos i j) (sub_pos.mpr h))
  rintro ⟨i,j,_,h⟩ hfit
  have he := sub_pos.mpr ((Outcome.lt_iff ..).mp h).2
  change 0 < dot (X.weights i j).weight (fun c => X.env.score (pair i j c) none) - X.env.score worker none at he
  rw [X.pair_score] at he
  exact (mul_nonpos_of_nonneg_of_nonpos (X.volume_pos i j).le (sub_nonpos.mpr (hfit i j))).not_gt he

/-- A non-refundable commitment fee is rational strictly below the premium. -/
theorem fee_iff (i j : I) (fee : ℝ) :
    X.env.score worker none <
      dot (X.weights i j).weight (fun c => X.env.score (pair i j c) none) - fee ↔
    fee < X.volume i j * (X.lo i - X.hi j) := by
  rw [← X.pair_score,lt_sub_comm]

/-- Two public contexts, each with an interior, action-sensitive response. -/
def exampleFork : Fork Bool where
  prior := ⟨fun _ => 1/2,fun _ => by norm_num,by rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false)]; norm_num⟩
  full _ := by norm_num
  menu _ := ⟨1/2,1/4,1/4,1/8,1/8,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  prize b := if b then 2 else 0

theorem example_fails : ¬∃ π, exampleFork.env.Joint exampleFork.env.lengths π := by
  rw [exampleFork.lengths_iff]
  intro h
  have := h true false
  norm_num [lo,hi,Button.bid,Button.ask,exampleFork] at this

theorem example_recovers : ∃ π, exampleFork.env.Joint (ledger (id : Bool → Bool)) π :=
  exampleFork.full_ledger

theorem reach (i : I) : X.env.visit worker (some i) none = X.env.step none work (some i) := by
  have e : ∀ j, X.env.visit worker (some i) (some j) = if j = i then 1 else 0 := by
    intro j
    unfold visit; rw [X.env.total_eq]
    simp [dot,ShutdownEnv.step,env]
  unfold visit
  rw [X.env.total_eq, if_neg (by simp), zero_add]
  change dot (X.env.step none work) (X.env.visit worker (some i)) = _
  simp only [dot,univ_option,sum_insertNone,e]
  simp [ShutdownEnv.step,env,mul_ite]

theorem example_reach (i : Bool) : exampleFork.env.visit worker (some i) none = 1/4 := by
  rw [exampleFork.reach]; norm_num [ShutdownEnv.step,env,exampleFork]

theorem example_premium : dot (exampleFork.weights true false).weight
    (fun c => exampleFork.env.score (pair true false c) none) - exampleFork.env.score worker none = 1/32 := by
  rw [exampleFork.pair_score]
  simp only [volume,downMass,upMass,example_reach]
  norm_num [lo,hi,Button.bid,Button.ask,exampleFork]

end Strategic.Fork
