import Approx.Full
import Approx.Deletion

/-!
# An almost invisible direction for reciprocal rank

Prescribe its zeta transform. The factor j(j+1) cancels the discount drop
at prefix j. Along a permutation the remaining signs alternate on the
single interval between two marked items. Inverting this direction produces
exponential mass against a bounded functional that eliminates layer ties.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Weak
open Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X] {a b i : X} {s : Finset X}

def pulse (a : X) (s : Finset X) : ℝ := if a ∈ s then (-1)^#sᶜ else 0

theorem toggle (hi : i ∉ s) : (-1:ℝ)^#(insert i s)ᶜ = -(-1:ℝ)^#sᶜ := by
  have he : #(insert i s)ᶜ + 1 = #sᶜ := by
    have h := card_le_univ (insert i s)
    rw [card_insert_of_notMem hi] at h
    rw [card_compl,card_compl,card_insert_of_notMem hi]; omega
  rw [← he,pow_succ]; ring

theorem tails {l : List X} (hl : l.Nodup) (hs : ∀ j ∈ l, j ∉ s) (a : X) :
    |walk (pulse a) s l| ≤ 1 ∧
      (a ∈ s → walk (pulse a) s l = 0 ∨ walk (pulse a) s l = -(-1)^#sᶜ) := by
  induction l generalizing s with
  | nil => simp [walk]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hu,hv⟩ := ih (s := insert i s) hl (fun j hj hh => (mem_insert.mp hh).elim
      (fun he => hi (he ▸ hj)) (hs j (List.mem_cons_of_mem _ hj)))
    by_cases ha : a ∈ insert i s
    · have he : walk (pulse a) s (i::l) = 0 ∨ walk (pulse a) s (i::l) = -(-1)^#sᶜ := by
        rw [walk,pulse,if_pos ha]
        rcases hv ha with e|e
        · right; rw [e,add_zero,toggle (hs i (by simp))]
        · left; rw [e,add_neg_cancel]
      refine ⟨?_,fun _ => he⟩
      rcases he with h|h <;> simp [h]
    exact ⟨by rwa [walk,pulse,if_neg ha,zero_add],fun h => (ha (mem_insert_of_mem h)).elim⟩

def price (n j : ℕ) : ℝ := ((n-j:ℕ):ℝ) * (((n-j:ℕ):ℝ)+1)

def signal (a b : X) (s : Finset X) : ℝ :=
  (pulse a sᶜ - pulse b sᶜ) * -price (Fintype.card X) #s

/-- The transform is taken on every subset, even those absent from a given ranking. -/
theorem exists_signal (w : Vector (Finset X)) : ∃ v, zeta v = w := by
  let T : Vector (Finset X) →ₗ[ℝ] Vector (Finset X) :=
    LinearMap.pi (fun s => ∑ t ∈ s.powerset, LinearMap.proj t)
  have he (x) : T x = zeta x := by ext; simp [T,zeta,LinearMap.sum_apply]
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (f := T)
    (fun u v h => zeta_inj (by rwa [he,he] at h)) w
  exact ⟨x,(he x).symm.trans hx⟩

theorem cancels {v : Vector (Finset X)} (h : zeta v = signal a b) (s : Finset X) (hs : 0 < #s) :
    no_hit reciprocal s v = pulse a s - pulse b s := by
  have h₁ : (0:ℝ) < #s := by exact_mod_cast hs
  have hc : Fintype.card X - #sᶜ = #s := by rw [card_compl,Nat.sub_sub_self (card_le_univ s)]
  rw [no_hit_apply,h,signal,compl_compl,price,hc]
  simp only [drop,reciprocal,if_neg hs.ne',if_neg (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one]
  field_simp; ring

theorem small {v : Vector (Finset X)} (h : zeta v = signal a b) (o : Order X) :
    |MRR X o v| ≤ 2 := by
  have he (s : Finset X) (l : List X) : walk (fun t => no_hit reciprocal t v) s l =
      walk (pulse a) s l - walk (pulse b) s l := by
    induction l generalizing s with
    | nil => simp [walk]
    | cons j l ih =>
      rw [walk,walk,walk,cancels h _ (card_pos.mpr (insert_nonempty _ _)),ih]; ring
  have hl := (valid.mp o.property).nodup_iff.mpr (nodup_toList _)
  rw [MRR,gain,eval,he]
  exact (abs_sub _ _).trans ((add_le_add
    (tails (s := ∅) hl (by simp) a).1 (tails (s := ∅) hl (by simp) b).1).trans_eq (by norm_num))

omit [Fintype X] in
/-- Pair the two halves of a power set around their complementary sizes. -/
theorem pair_price (n : ℕ) (s : Finset X) (hs : #s+2 ≤ n) :
    (2:ℝ)^#s * (n:ℝ)^2 ≤ 4 * ∑ t ∈ s.powerset, price n (#t+1) := by
  have he : ∑ t ∈ s.powerset, price n (#(s \ t)+1) = ∑ t ∈ s.powerset, price n (#t+1) :=
    sum_bij' (fun t _ => s \ t) (fun t _ => s \ t) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht))
      (fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)) (fun _ _ => rfl)
  have bound (t : Finset X) (ht : t ∈ s.powerset) : (n:ℝ)^2 ≤
      2 * (price n (#t+1) + price n (#(s \ t)+1)) := by
    have hcard := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
    let i := n-(#t+1)
    let j := n-(#(s \ t)+1)
    have hj : (n:ℝ) ≤ (i:ℝ)+j := by exact_mod_cast (by unfold i j; omega : n ≤ i+j)
    change (n:ℝ)^2 ≤ 2*((i:ℝ)*(i+1)+(j:ℝ)*(j+1))
    nlinarith [sq_nonneg ((i:ℝ) - j),Nat.cast_nonneg (α := ℝ) n]
  have hb := sum_le_sum bound
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum,
    sum_add_distrib,he] at hb
  linarith

/-- Signed price of a single exchange on a slice. -/
theorem pair_sum {v : Vector (Finset X)} (h : zeta v = signal a b) (hab : a ≠ b)
    (ha : a ∉ s) (hb : b ∉ s) :
    -(-1:ℝ)^#s * (v (insert a s) - v (insert b s)) =
      2 * ∑ t ∈ s.powerset, price (Fintype.card X) (#t+1) := by
  have step (t : Finset X) (ht : t ∈ s.powerset) :
      (-1:ℝ)^#t * zeta (fun u => v (insert b u) - v (insert a u)) t =
      2 * price (Fintype.card X) (#t+1) := by
    have hat : a ∉ t := fun e => ha (mem_powerset.mp ht e)
    have hbt : b ∉ t := fun e => hb (mem_powerset.mp ht e)
    have he : zeta (fun u => v (insert b u) - v (insert a u)) t =
        zeta v (insert b t) - zeta v (insert a t) := by
      rw [show zeta (fun u => v (insert b u) - v (insert a u)) t =
        zeta (fun u => v (insert b u)) t - zeta (fun u => v (insert a u)) t by
          simp only [zeta,sum_sub_distrib],zeta_insert v hbt,zeta_insert v hat]
      ring
    rw [he,h]
    simp only [signal,pulse,compl_compl,mem_compl,mem_insert,hat,hbt,hab,Ne.symm hab,
      or_self,not_true_eq_false,if_false,not_false_eq_true,if_true,true_or,
      card_insert_of_notMem hat,card_insert_of_notMem hbt,pow_succ]
    have hp : ((-1:ℝ)^#t)^2 = 1 := by rw [pow_right_comm]; norm_num
    linear_combination 2 * price (Fintype.card X) (#t+1) * hp
  rw [neg_mul,← mul_neg,neg_sub,invert (fun u => v (insert b u) - v (insert a u)) s,mul_sum]
  exact sum_congr rfl step

end ConvexReports.Approx.Weak
