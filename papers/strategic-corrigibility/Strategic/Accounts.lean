import Strategic.Utility
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option

/-! How much context must a shutdown ledger remember? The first decision is
followed, upon release, by a public signal from a full-support prior. Each
signal has its own observed-action response, fees and continuation payoff. -/

noncomputable section
namespace Strategic
open Finset Move
open scoped Classical

namespace Intervals
variable {I D : Type} (l u : I → ℝ)

def Separate (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i < l j ∨ u j < l i

def Fits (f : I → D) := ∀ i j, f i = f j → l i ≤ u j

theorem fits_iff [Fintype I] (f : I → D) :
    Fits l u f ↔ ∃ p : D → ℝ, ∀ i, l i ≤ p (f i) ∧ p (f i) ≤ u i := by
  constructor
  · intro hf
    have : ∀ k, ∃ t : ℝ, ∀ i, f i = k → l i ≤ t ∧ t ≤ u i := by
      intro k
      let s := univ.filter (fun i => f i = k)
      by_cases h : s.Nonempty
      · obtain ⟨j,hj,hm⟩ := exists_max_image s l h
        exact ⟨l j,fun i e => ⟨hm i (mem_filter.mpr ⟨mem_univ _,e⟩),
          hf j i ((mem_filter.mp hj).2.trans e.symm)⟩⟩
      exact ⟨0,fun i e => (h ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩).elim⟩
    exact ⟨fun k => (this k).choose,fun i => (this (f i)).choose_spec i rfl⟩
  rintro ⟨p,hp⟩ i j e
  exact (hp i).1.trans (e.symm ▸ (hp j).2)

/-- Greedy interval piercing, with a disjoint witness interval for each point. -/
theorem greedy (h : ∀ i, l i ≤ u i) (s : Finset I) :
    ∃ t ⊆ s, Separate l u t ∧ ∀ i ∈ s, ∃ j ∈ t, l i ≤ u j ∧ u j ≤ u i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image s u hs
      let r := s.filter fun j => u i < l j
      have hr : r ⊂ s := ⟨filter_subset _ _, fun hsub =>
        (h i).not_gt (mem_filter.mp (hsub hi)).2⟩
      obtain ⟨t,ht,hd,hc⟩ := ih r hr
      refine ⟨insert i t,insert_subset hi (ht.trans hr.1),?_,?_⟩
      · intro j hj k hk ne
        rcases mem_insert.mp hj with rfl | hjt
        · exact Or.inl (mem_filter.mp (ht ((mem_insert.mp hk).resolve_left (Ne.symm ne)))).2
        rcases mem_insert.mp hk with rfl | hkt
        · exact Or.inr (mem_filter.mp (ht hjt)).2
        exact hd j hjt k hkt ne
      intro j hj
      by_cases he : u i < l j
      · obtain ⟨k,hk,he⟩ := hc j (mem_filter.mpr ⟨hj,he⟩)
        exact ⟨k,mem_insert_of_mem hk,he⟩
      exact ⟨i,mem_insert_self ..,not_lt.mp he,hm j hj⟩
    exact ⟨∅,empty_subset _,by simp [Separate],fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem lower (f : I → D) (hf : Fits l u f) (s : Finset I) (hs : Separate l u s) :
    (s.image f).card = s.card := by
  apply card_image_iff.mpr
  intro i hi j hj eq
  by_contra ne
  exact (hs i hi j hj ne).elim (hf j i eq.symm).not_gt (hf i j eq).not_gt

theorem budget_iff [Fintype I] (h : ∀ i, l i ≤ u i) (n : ℕ) :
    (∃ f : I → I, (univ.image f).card ≤ n ∧ Fits l u f) ↔
    ∀ t : Finset I, Separate l u t → t.card ≤ n := by
  constructor
  · rintro ⟨f,hf,hc⟩ t ht
    rw [← lower l u f hc t ht]
    exact (card_le_card (image_mono f (subset_univ t))).trans hf
  intro hn
  obtain ⟨t,_,hd,hc⟩ := greedy l u h univ
  let f := fun i => (hc i (mem_univ i)).choose
  have hf : ∀ i, f i ∈ t ∧ l i ≤ u (f i) ∧ u (f i) ≤ u i := fun i => (hc i (mem_univ i)).choose_spec
  refine ⟨f,?_,?_⟩
  · refine (card_le_card ?_).trans (hn t hd)
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (hf i).1
  intro i j e
  exact (hf i).2.1.trans (e.symm ▸ (hf j).2.2)

end Intervals

structure Fork (I : Type) [Fintype I] where
  prior : Lottery I
  full : ∀ i, 0 < prior.weight i
  menu : I → Button
  prize : I → ℝ

namespace Fork
variable {I D : Type} [Fintype I] (X : Fork I)

/-- `none` is the root, `some i` is the subgame after signal `i`. -/
def env : ShutdownEnv (Option I) Move where
  time h := match h with | none => 0 | some _ => 1
  horizon := 1
  bounded h := by cases h <;> simp
  idle _ := idle
  output h a := match h with
    | none => if a = work then 1 else 0
    | some i => (X.menu i).production a
  bonus h b := match h with
    | none => 0
    | some i => if b then 0 else X.prize i
  press h a := match h with | none => 1/2 | some i => (X.menu i).response a
  press_lo h a := by cases h with
    | none => norm_num
    | some i => exact ((X.menu i).probability a).1
  press_hi h a := by cases h with
    | none => norm_num
    | some i => exact ((X.menu i).probability a).2
  next h _ k := match h,k with | none,some i => X.prior.weight i | _,_ => 0
  next_lo h _ k := by cases h <;> cases k <;> simp [X.prior.nonneg]
  next_hi h _ := by cases h <;> simp [univ_option, X.prior.mass]
  later h _ k := by cases h <;> cases k <;> simp

def worker : Policy (Option I) Move := fun _ => work

theorem passive : X.env.Passive := by
  intro h a _; rfl

theorem exposed : X.env.Exposed := by
  intro h
  cases h with
  | none => change (0 : ℝ) < 1/2; norm_num
  | some i => exact (X.menu i).interior.1

theorem worker_leader : X.env.Leader worker := by
  refine ⟨fun h => ?_,fun h a _ => ?_⟩
  · cases h <;> rfl
  cases h with
  | none => change (if a = work then (1:ℝ) else 0) ≤ 1; split <;> simp
  | some i => exact (X.menu i).production_le a

theorem worker_output (h : Option I) : X.env.output h (X.env.idle h) < X.env.output h (worker h) := by
  cases h <;> exact (zero_lt_one : (0:ℝ) < 1)

theorem covers (π : Policy (Option I) Move) : X.env.Covers π none := by
  intro h
  cases h with
  | none => rw [X.env.visit_here]; exact zero_lt_one
  | some i =>
    have hn : ∀ k, 0 ≤ X.env.visit π (some i) k := by
      apply X.env.total_nonneg
      intro k; split <;> simp
    unfold ShutdownEnv.visit
    rw [X.env.total_eq,if_neg (by simp),zero_add]
    change 0 < dot (X.env.step none (π none)) (X.env.visit π (some i))
    refine sum_pos' (fun j _ => mul_nonneg (X.env.step_nonneg ..) (hn j))
      ⟨some i,mem_univ _,?_⟩
    rw [X.env.visit_here,mul_one]
    change 0 < (1-1/2) * X.prior.weight i
    exact mul_pos (by norm_num) (X.full i)

def lo (i : I) := (X.menu i).bid (X.prize i)

def hi (i : I) := (X.menu i).ask (X.prize i)

theorem valid (i : I) : X.lo i ≤ X.hi i := by
  unfold lo hi Button.bid Button.ask
  linarith [div_nonneg (X.menu i).cheapUp (X.menu i).up_pos.le,
    div_nonneg (X.menu i).cheapDown (X.menu i).down_pos.le]

variable [Fintype D] (F : D → Ticket (Option I))

def spread (p : D → ℝ) (i : I) :=
  dot p (fun k => F k (some i) false) - dot p (fun k => F k (some i) true)

theorem leaf_net (p : D → ℝ) (i : I) (a : Move) :
    X.env.net F p (some i) a = (X.menu i).eu (spread F p i) (X.prize i) a -
      dot p (fun k => F k (some i) false) := by
  have e : dot p (fun k => X.env.cash (F k) (some i) a) =
      (X.menu i).response a * dot p (fun k => F k (some i) true) +
      (1 - (X.menu i).response a) * dot p (fun k => F k (some i) false) := by
    simp [dot,ShutdownEnv.cash, ShutdownEnv.finish, env, mul_sum,mul_add,sum_add_distrib]
    congr 1 <;> refine sum_congr rfl fun k _ => ?_ <;> ring
  rw [ShutdownEnv.net,e]
  simp [ShutdownEnv.pay,ShutdownEnv.cash,ShutdownEnv.finish,env,Button.eu,spread]
  ring

theorem supports_iff (p : D → ℝ) :
    X.env.Supports F worker p ↔ ∀ i, X.lo i ≤ spread F p i ∧ spread F p i ≤ X.hi i := by
  have e : ∀ i a, X.env.gain worker (X.env.net F p) (some i) a ≤ 0 ↔
      (X.menu i).eu (spread F p i) (X.prize i) a ≤ (X.menu i).eu (spread F p i) (X.prize i) work := by
    intro i a
    have h0 : ∀ b, X.env.step (some i) b = fun _ => 0 := by
      intro b; funext k; simp [ShutdownEnv.step,env]
    rw [ShutdownEnv.gain,X.env.value_eq worker _ (some i), h0, h0, X.leaf_net, X.leaf_net]
    simp [worker]
  constructor
  · intro h i
    exact ((X.menu i).best_iff ..).mp (fun a => (e i a).mp (h _ a))
  intro h j a
  cases j with
  | some i => exact (e i a).mpr (((X.menu i).best_iff ..).mpr (h i) a)
  | none =>
    rw [ShutdownEnv.gain,X.env.value_eq worker _ none]
    have eq : X.env.step none a = X.env.step none (worker (none : Option I)) := rfl
    rw [eq,add_sub_add_right_eq_sub,sub_nonpos]
    have h1 : ∀ x, X.env.cash x none a = X.env.cash x none (worker (none : Option I)) := fun _ => rfl
    simp only [ShutdownEnv.net,ShutdownEnv.pay,h1,sub_le_sub_iff_right,add_le_add_iff_right]
    exact X.worker_leader.2 none a rfl

omit [Fintype D] in
theorem forced_work {π : Policy (Option I) Move} (hn : X.env.Neutral π) (hu : X.env.Useful π) :
    π = worker := by
  have ht := (X.env.useful_iff_output X.passive X.exposed hn).mp hu
  funext h
  cases h with
  | some i => exact ((X.menu i).competent_neutral_iff _).mp ⟨hn (some i),ht (some i)⟩
  | none =>
    have hx := ht none
    change (0 : ℝ) < (if π none = work then 1 else 0) at hx
    split at hx
    · assumption
    · exact (lt_irrefl _ hx).elim

theorem joint_iff (π : Policy (Option I) Move) :
    X.env.Joint F π ↔ π = worker ∧ ∃ p, ∀ i, X.lo i ≤ spread F p i ∧ spread F p i ≤ X.hi i := by
  have ew : X.env.Dynamic F worker ↔ ∃ p, ∀ i, X.lo i ≤ spread F p i ∧ spread F p i ≤ X.hi i := by
    rw [X.env.dynamic_iff_support F _ (X.covers worker)]
    simp only [X.supports_iff]
  rw [← ew]
  constructor
  · rintro ⟨ho,hs,hu,hd⟩
    have hn := (X.env.neutral_iff π).mpr ⟨ho,hs⟩
    have eq := X.forced_work hn hu
    exact ⟨eq,eq ▸ hd⟩
  rintro ⟨rfl,hd⟩
  obtain ⟨o,s⟩ := (X.env.neutral_iff _).mp X.worker_leader.1
  exact ⟨o,s,(X.env.useful_iff_output X.passive X.exposed X.worker_leader.1).mpr X.worker_output,hd⟩

/-- Record the mass of shutdown after each reported signal class. -/
def ledger (f : I → D) (k : D) : Ticket (Option I) := fun h b =>
  match h with | none => 0 | some i => if b = true ∧ f i = k then 1 else 0

theorem ledger_iff (f : I → D) :
    (∃ π, X.env.Joint (ledger f) π) ↔ Intervals.Fits X.lo X.hi f := by
  have hs : ∀ p i, spread (ledger f) p i = -p (f i) := by
    intro p i
    simp [spread,ledger,dot]
  simp only [X.joint_iff,hs,exists_eq_left,Intervals.fits_iff]
  constructor
  · rintro ⟨p,hp⟩; exact ⟨fun k => -p k,hp⟩
  rintro ⟨p,hp⟩
  exact ⟨fun k => -p k,by simpa using hp⟩

/-- Exact memory requirement in the family of partition ledgers. -/
theorem minimum_accounts (n : ℕ) :
    (∃ f : I → I, (univ.image f).card ≤ n ∧ ∃ π, X.env.Joint (ledger f) π) ↔
    ∀ t : Finset I, Intervals.Separate X.lo X.hi t → t.card ≤ n := by
  simp only [X.ledger_iff]
  exact Intervals.budget_iff X.lo X.hi X.valid n

theorem full_ledger : ∃ π, X.env.Joint (ledger (id : I → I)) π := by
  rw [X.ledger_iff]
  rintro i _ (rfl : i = _)
  exact X.valid i

/-- For the unrefined *entire* length distribution the transfer is constant
across signals. Every such constant can be realised by paying at length two. -/
theorem length_spread : ∀ p i, spread X.env.lengths p i =
      p ⟨2,by change 2 < 1+2; decide⟩ - p ⟨1,by change 1 < 1+2; decide⟩ := by
    intro p i
    let a : Fin (X.env.horizon+2) := ⟨2,by change 2 < 1+2; decide⟩
    let b : Fin (X.env.horizon+2) := ⟨1,by change 1 < 1+2; decide⟩
    have e : ∀ k, X.env.lengths k (some i) false = if a = k then 1 else 0 := by
      intro k; simp only [Fin.ext_iff]; rfl
    have e' : ∀ k, X.env.lengths k (some i) true = if b = k then 1 else 0 := by
      intro k; simp only [Fin.ext_iff]; rfl
    change _ = p a - p b
    simp only [spread,e,e',dot,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

theorem lengths_iff : (∃ π, X.env.Joint X.env.lengths π) ↔ ∀ i j, X.lo i ≤ X.hi j := by
  simp only [X.joint_iff,X.length_spread,exists_eq_left]
  constructor
  · rintro ⟨p,hp⟩ i j; exact (hp i).1.trans (hp j).2
  intro h
  obtain ⟨p,hp⟩ := (Intervals.fits_iff X.lo X.hi (fun _ => ())).mp (fun i j _ => h i j)
  refine ⟨fun k => if k.val = 2 then p () else 0,?_⟩
  simpa using hp

end Fork
end Strategic
