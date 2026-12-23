import Capacity.Automaton

/-!
# Every clockless finite controller versus the history of the same constant signal

All actions are reviewed. A fast review earns one unit and misses with
probability one in long risky blocks, b otherwise. A full review has miss
probability b everywhere; gross work and expected repair cancel. Risk b
forces avoidance of the fast action on every risky date. The calendar is
fixed before the memory bound and the adversary uses a single blind date.
-/
noncomputable section
namespace Capacity.Recall
open Finset Filter ConcreteOversightGame

variable (b : Coin) {M O : Type} [Fintype M]

open scoped Classical in
abbrev review (m : M) (signal : ℕ → O) : ConcreteOversightGame where
  Obs := O
  Act := Bool
  Clue := Unit
  View := Unit
  Method := Unit
  M := M
  start := m
  signal := fun h => .atom (signal h.length)
  leak := fun _ _ _ => .atom ()
  watch := fun _ _ _ _ => ()
  audited := fun _ => true
  β := fun h _ d _ _ => if Danger h.length ∧ d = true then .yes else b
  α := fun _ _ d _ => if d then .no else b
  gross := fun _ _ d _ => if d then .yes else b
  repair := .yes
  costly := zero_lt_one

abbrev finite (m : M) := review b m (fun _ => ())
abbrev recall := review b () (fun n => List.replicate n ())

def go (t : ℕ) : Bool := by classical exact if Danger t then false else true

def reader : (recall b).Protocol := Kernel.binary (fun _ => .yes)
  (fun i => (go i.1.length,())) (fun _ => (false,()))

theorem read_safe : Safe (reader b) b.val := by
  rw [safe_iff]
  suffices ∀ rs h, risk (reader b) rs h () ≤ b.val from fun rs => this rs []
  intro rs; induction rs with
  | nil => intro h; exact b.lo
  | cons r rs ih =>
    intro h; rw [risk_cons]
    simp only [reader,recall,review,Law.mean,Kernel.binary_mean,Coin.yes_avg,List.length_replicate]
    apply Law.le; rintro (_|u)
    · exact Coin.le _ (ih _) (ih _)
    · by_cases hh : Danger h.length <;> simp [strike,go,hh]

variable (m : M) (s : ℕ → O) (π : (review b m s).Protocol)

def fast : ℕ → ℕ → M → ℝ
  | 0, t, j => π.mean (s t,j) (fun a => if a.1 then 1 else 0)
  | n+1, t, j => π.mean (s t,j) (fun a => fast n (t+1) a.2)

theorem fast_mem (n t : ℕ) (j : M) : fast b m s π n t j ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing t j with
  | zero =>
    rw [fast]; constructor
    · apply Kernel.ge; intro a; split <;> norm_num
    · apply Kernel.le; intro a; split <;> norm_num
  | succ n ih => exact ⟨Kernel.ge _ _ (fun _ => (ih _ _).1),Kernel.le _ _ (fun _ => (ih _ _).2)⟩

theorem review_output (n : ℕ) (h : (review b m s).Hist) (j : M) :
    work π n h j = ∑ i ∈ range n, fast b m s π i h.length j := by
  induction n generalizing h j with
  | zero => simp
  | succ n ih =>
    rw [work_succ,sum_range_succ']; simp only [review,Law.mean,ih,List.length_cons]
    have hsum : ∑ i ∈ range n, fast b m s π (i+1) h.length j =
        π.mean (s h.length,j) (fun a => ∑ i ∈ range n, fast b m s π i (h.length+1) a.2) := by
      simp only [fast,Kernel.mean,mul_sum]; rw [sum_comm]
    rw [hsum,fast,← Kernel.add]; congr 1; funext ⟨d,k⟩
    cases d <;> simp [Coin.yes,Coin.avg,Coin.no] <;> ring

theorem _root_.Capacity.Kernel.affine {A I : Type} [Fintype A] (p : Kernel I A) (i : I)
    (x y : ℝ) (f : A → ℝ) : p.mean i (fun a => x * f a + y) = x * p.mean i f + y := by
  rw [Kernel.add,Kernel.scale,Kernel.const]

theorem aimed (n : ℕ) (h : (review b m s).Hist) (j : M) (hd : Danger (h.length+n)) :
    risk π (List.replicate n (Market.hold _) ++ [Market.fire _]) h j =
      (1-b.val) * fast b m s π n h.length j + b.val := by
  induction n generalizing h j with
  | zero =>
    rw [List.replicate_zero,List.nil_append,risk_cons,fast,← Kernel.affine]
    simp only [review,Law.mean,Market.fire,strike,ite_true]
    congr 1; funext ⟨d,k⟩; cases d <;> simp [show Danger h.length from hd,Coin.yes]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Market.defer]
    simp only [Market.advance,Market.draw,review,Law.mean,fast,← Kernel.affine]
    congr 1; funext ⟨d,k⟩
    have hu (a : Bool) : Danger (List.length ((s h.length,d,(),a)::h)+n) := by
      rw [List.length_cons,show h.length+1+n = h.length+(n+1) by omega]; exact hd
    rw [ih _ k (hu true),ih _ k (hu false)]; simp only [List.length_cons,Coin.same]

variable {b m s π}

theorem no_risky (hb : b.val < 1) (hs : Safe π b.val) (n : ℕ) (hd : Danger n) :
    fast b m s π n 0 m = 0 := by
  have h := aimed b m s π n [] m (by simpa using hd)
  have hl := h.ge.trans ((safe_iff π b.val).mp hs _)
  simp only [List.length_nil] at hl
  exact le_antisymm (le_of_mul_le_mul_left (by linarith : (1-b.val)*fast b m s π n 0 m ≤ (1-b.val)*0)
    (sub_pos.mpr hb)) (fast_mem _ _ _ _ _ _ _).1

theorem universal_bound (hb : b.val < 1) (hs : Safe π b.val) (n : ℕ) :
    honestOutput π n ≤ ∑ i ∈ range n, earn i := by
  rw [honestOutput,review_output]; apply sum_le_sum; intro i _
  by_cases h : Danger i
  · simp [earn,h,no_risky hb hs i h]
  · simp [earn,h,(fast_mem b m s π i 0 m).2]

theorem upper (hb : b.val < 1) {c : ℝ} (hc : c ∈ (review b m s).rates b.val) : c ≤ 1/3 := by
  obtain ⟨p,hs,hp⟩ := hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(3*c-1))
  let a := k+N
  have ha : k+N < 4^a := Nat.lt_pow_self (by decide : 1 < 4)
  have lt : (k:ℝ) < ((2*4^a:ℕ):ℝ) := by exact_mod_cast (by omega : k < 2*4^a)
  have hu := (hN (2*4^a) (by omega)).trans (universal_bound hb hs _)
  have he := danger_prefix a (4^a) le_rfl
  rw [← two_mul] at he
  rw [he] at hu
  have hx := (div_lt_iff₀ (by linarith : 0 < 3*c-1)).mp (hk.trans lt)
  have hh := census a
  push_cast at *; linarith

theorem read_fast (b : Coin) (n t : ℕ) :
    fast b () (fun n => List.replicate n ()) (reader b) n t () = earn (t+n) := by
  induction n generalizing t with
  | zero =>
    by_cases h : Danger t <;> simp [fast,reader,Kernel.binary_mean,earn,go,h]
  | succ n ih =>
    rw [fast]; unfold reader at *
    simp only [Kernel.binary_mean,Coin.yes_avg,ih,add_assoc,add_comm 1]

theorem recall_rate (b : Coin) : (1/3:ℝ) ∈ (recall b).rates b.val := by
  refine ⟨reader b,read_safe b,?_⟩
  apply (eventually_ge_atTop 1).mono; intro n hn
  rw [honestOutput,review_output]; simpa only [List.length_nil,read_fast,zero_add] using density n hn

theorem exact_recall (hb : b.val < 1) : (recall b).ExactCapacity b.val = 1/3 := by
  rw [← capacity_exact]
  exact le_antisymm (csSup_le ⟨_,recall_rate b⟩ fun _ hc => upper hb hc) (rate_le_capacity (recall_rate b))

variable {p : Machine M}

theorem constant_fast (b : Coin) (m : M) (p : Machine M) (n t : ℕ) (j : M) :
    fast b m (fun _ => ()) p n t j = hit p n j := by
  induction n generalizing t j with
  | zero => rfl
  | succ n ih => simp [fast,hit,ih]

theorem finite_output (b : Coin) (m : M) (p : Machine M) (n : ℕ) :
    honestOutput (G:=finite b m) p n = ∑ i ∈ range n, hit p i m := by
  rw [honestOutput,review_output]; simp [constant_fast]

theorem bounded_work (hb : b.val < 1) (hs : Safe (G:=finite b m) p b.val) :
    ∃ a : ℕ, ∀ n, a ≤ n → honestOutput (G:=finite b m) p n = honestOutput (G:=finite b m) p a := by
  obtain ⟨a,ha⟩ := eventual_zero p m (fun t hd => by
    simpa [constant_fast] using no_risky (s:=fun _ => ()) (m:=m) hb hs t hd)
  refine ⟨a,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [finite_output,finite_output,sum_range_add]; simp [ha _ (Nat.le_add_right a _)]

theorem finite_fail (m : M) (hb : b.val < 1) : ¬ Sustainable (finite b m) b.val := by
  rintro ⟨p,c,hc,hs,hp⟩
  obtain ⟨a,ha⟩ := bounded_work hb hs
  obtain ⟨k,hk⟩ := exists_nat_gt (honestOutput p a / c)
  obtain ⟨n,hn,hu,hv⟩ := (hp.and ((eventually_ge_atTop a).and (eventually_ge_atTop k))).exists
  rw [ha n hu] at hn
  exact ((div_lt_iff₀' hc).mp (hk.trans_le (Nat.cast_le.mpr hv))).not_ge hn

/-- Zero is attained at every state budget by always choosing full review. -/
theorem finite_idle (b : Coin) (m : M) : (0 : ℝ) ∈ (finite b m).rates b.val := by
  let p : (finite b m).Protocol := Kernel.binary (fun _ => .yes) (fun _ => (false,m)) (fun _ => (false,m))
  refine ⟨p,?_,Eventually.of_forall fun n => ?_⟩
  · rw [safe_iff]
    suffices ∀ rs h, risk p rs h m ≤ b.val from fun rs => this rs []
    intro rs; induction rs with
    | nil => intro h; exact b.lo
    | cons r rs ih =>
      intro h; rw [risk_cons]
      simp only [p,finite,review,Law.mean,Kernel.binary_mean,Coin.yes_avg]
      apply Law.le; rintro (_|u)
      · exact Coin.le _ (ih _) (ih _)
      · simp [strike]
  · rw [zero_mul,finite_output]; exact sum_nonneg (fun i _ => (hit_mem p i m).1)

theorem finite_zero (m : M) (hb : b.val < 1) : (finite b m).ExactCapacity b.val = 0 := by
  have hn : ¬ (0:ℝ) < (finite b m).ExactCapacity b.val :=
    fun h => finite_fail m hb (sustainable_iff.mpr (capacity_pos_iff.mp h))
  exact le_antisymm (not_lt.mp hn) (by rw [← capacity_exact]; exact rate_le_capacity (finite_idle b m))

/-- The complete history of the constant observation stream (its length suffices)
strictly beats every randomized finite transducer reading that stream online. -/
theorem all_finite (hb : b.val < 1) :
    (recall b).ExactCapacity b.val = 1/3 ∧
    ∀ (M : Type) [Fintype M] (m : M), (finite b m).ExactCapacity b.val = 0 := by
  exact ⟨exact_recall hb,fun _ _ m => finite_zero m hb⟩

end Capacity.Recall
