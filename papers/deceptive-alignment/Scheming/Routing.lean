import Scheming.Minimum

/-! The cost of pooling two rows. The additive penalty in rejected modes is
h²/12 rounded to the nearest integer, h = depth minus one. -/
namespace Scheming.Mixed
open Finset

def packed (k : ℕ) : T → ℕ := ![(k+2)/3,(k+1)/3,k/3]
def balanced (k : ℕ) := tri ((k+2)/3) + tri ((k+1)/3) + tri (k/3)
def duo (h : ℕ) := tri ((h+1)/2) + tri (h/2)
def pooledTies (h : ℕ) := tri h + duo h

private theorem twice (k : ℕ) : 2*tri k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => unfold tri at *; rw [Nat.choose_succ_succ,Nat.choose_one_right]; linarith

/-- Supporting line through the two adjacent integer minimizers. -/
private theorem support (k x : ℕ) : (k+1)*x ≤ tri x + tri k := by
  rcases le_or_gt x k with h|h <;> nlinarith [twice k,twice x]

private theorem adjacent (k x : ℕ) (h : k ≤ x) (e : x ≤ k+1) :
    (k+1)*x = tri x + tri k := by
  rcases show x = k ∨ x = k+1 by omega with he|he <;> rw [he] <;> nlinarith [twice k,twice (k+1)]

private theorem three_line (k : ℕ) : (k/3+1)*k = balanced k + 3*tri (k/3) := by
  have a := adjacent (k/3) ((k+2)/3) (by omega) (by omega)
  have b := adjacent (k/3) ((k+1)/3) (by omega) (by omega)
  have c := adjacent (k/3) (k/3) le_rfl (by omega)
  unfold balanced
  linarith [congrArg (fun x => (k/3+1)*x) (show (k+2)/3+(k+1)/3+k/3 = k by omega)]

private theorem two_line (h : ℕ) : (h/2+1)*h = duo h + 2*tri (h/2) := by
  have a := adjacent (h/2) ((h+1)/2) (by omega) (by omega)
  have b := adjacent (h/2) (h/2) le_rfl (by omega)
  unfold duo
  linarith [congrArg (fun x => (h/2+1)*x) (show (h+1)/2+h/2 = h by omega)]

theorem balanced_lower (s : T → ℕ) (k : ℕ) (he : (∑ i, s i) = k) :
    balanced k ≤ ∑ i, tri (s i) := by
  rw [Fin.sum_univ_three] at he ⊢
  linarith [three_line k,support (k/3) (s 0),support (k/3) (s 1),support (k/3) (s 2),
    congrArg (fun x => (k/3+1)*x) he]

theorem balanced_min {budget : (T → ℕ) → Prop} (k : ℕ) (hp : budget (packed k)) :
    IsLeast (plans budget k) (balanced k) := by
  refine ⟨⟨packed k,hp,?_,?_⟩,?_⟩
  · rw [Fin.sum_univ_three]; change (k+2)/3+(k+1)/3+k/3 = k; omega
  · rw [Fin.sum_univ_three]; rfl
  · rintro _ ⟨s,_,he,rfl⟩; exact balanced_lower s k he

def routed (v : Fidelity) (q : ℕ) (s : T → ℕ) := Fits q (load (block v) s) .adaptive

theorem routed_mono (v : Fidelity) (q : ℕ) (s t : T → ℕ) (le : ∀ i, s i ≤ t i) :
    routed v q t → routed v q s := fits_mono fun _ => sum_le_sum fun i _ => le i

private theorem price_le {a q : ℕ} (h : price a ≤ 2^q) : a ≤ q := by
  by_cases hz : a = 0
  · omega
  rw [price,if_neg hz] at h; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem routed_room {M q : ℕ} (v : Fidelity) (hw : q+2 ≤ M) (s : T → ℕ) (h : routed v q s)
    (i : T) : s i + 2 ≤ M := by
  have le : price (load (block v) s (block v i)) ≤ 2^q :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (block v i))).trans h
  have sub : s i ≤ load (block v) s (block v i) :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i,rfl⟩)
  exact (Nat.add_le_add_right (sub.trans (price_le le)) 2).trans hw

private theorem coarse_iff (s : T → ℕ) (q : ℕ) : routed .coarse q s ↔
    price (s 0) + price (s 1 + s 2) ≤ 2^q := by
  norm_num [routed,Fits,load,sum_filter,block,Fin.sum_univ_three,show (2:T) ≠ 0 by decide,
    show ∀ i : T, (if i = 0 then (0:T) else 1) ≠ 2 from fun i => by split <;> decide,
    show price 0 = 0 by rfl]

private theorem force_half (h a b : ℕ) (hh : 3 ≤ h) (he : a+b = 2*h)
    (hp : price a + price b ≤ 2^(h+1)) : a = h ∧ b = h := by
  have each (x y : ℕ) (et : x+y = 2*h) (fit : price x + price y ≤ 2^(h+1)) : x ≤ h := by
    have hx := price_le (a := x) (q := h+1) (by omega)
    by_contra! big
    have pos : 0 < price y := by rw [price,if_neg (by omega)]; positivity
    have full : price x = 2^(h+1) := by rw [price,if_neg (by omega),show x = h+1 by omega]
    omega
  have ha := each a b he hp
  have hb := each b a (by omega) (by omega)
  omega

/-- Both block loads are forced. Within the doubleton the best split is balanced. -/
theorem pooled_min (h : ℕ) (hh : 3 ≤ h) :
    IsLeast (plans (routed .coarse (h+1)) (2*h)) (pooledTies h) := by
  refine ⟨⟨![h,(h+1)/2,h/2],?_,?_,?_⟩,?_⟩
  · rw [coarse_iff]; change price h + price ((h+1)/2+h/2) ≤ _
    rw [show (h+1)/2+h/2=h by omega,price,if_neg (by omega),pow_succ]; omega
  · rw [Fin.sum_univ_three]; change h+(h+1)/2+h/2 = 2*h; omega
  · rw [Fin.sum_univ_three]; exact add_assoc _ _ _
  · rintro _ ⟨s,hp,he,rfl⟩
    rw [Fin.sum_univ_three] at he ⊢
    obtain ⟨ha,hb⟩ := force_half h _ _ hh (by rw [← add_assoc]; exact he) ((coarse_iff s _).mp hp)
    rw [ha,add_assoc,pooledTies]
    apply Nat.add_le_add_left
    linarith [two_line h,support (h/2) (s 1),support (h/2) (s 2),congrArg (fun x => (h/2+1)*x) hb]

theorem full_min (h : ℕ) (hh : 3 ≤ h) :
    IsLeast (plans (routed .full (h+1)) (2*h)) (balanced (2*h)) := by
  apply balanced_min
  unfold routed; rw [full_load,Fits,Fin.sum_univ_three]
  have le (x : ℕ) (hx : x ≤ h-1) : price x ≤ 2^(h-1) := by
    unfold price; split
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_right (by decide) hx
  have a := le (packed (2*h) 0) (by change (2*h+2)/3 ≤ _; omega)
  have b := le (packed (2*h) 1) (by change (2*h+1)/3 ≤ _; omega)
  have c := le (packed (2*h) 2) (by change 2*h/3 ≤ _; omega)
  rw [show h+1 = (h-1)+2 by omega,pow_add]; omega

/-- Exact rounding identity: the correction to h² in twelve times the gap
is +3 for odd h and −4 for h not divisible by three, added together. -/
theorem rounding (h : ℕ) :
    12*pooledTies h + (if h%3 = 0 then 0 else 4) = 12*balanced (2*h) + h*h + 3*(h%2) := by
  have two : 4*duo h = h*h + 2*h + h%2 := by
    have eq := two_line h; have t := twice (h/2)
    have r : h = 2*(h/2)+h%2 := by omega
    generalize h/2 = k at eq t r
    rcases Nat.mod_two_eq_zero_or_one h with hr|hr <;> rw [hr] at r ⊢ <;>
      rw [r] at eq ⊢ <;> linarith
  have three : 6*balanced (2*h) = 4*h*h + 6*h + (if h%3 = 0 then 0 else 2) := by
    have eq := three_line (2*h); have t := twice (2*h/3)
    have r : 2*h = 3*(2*h/3)+(2*h)%3 := by omega
    have base : 4*h*h + 6*h = (2*h)*(2*h) + 3*(2*h) := by ring
    rw [base]
    generalize 2*h/3 = k at eq t r
    rcases show (2*h)%3 = 0 ∨ (2*h)%3 = 1 ∨ (2*h)%3 = 2 by omega with hr|hr|hr <;>
      rw [hr] at r <;> rw [r] at eq ⊢ <;> split <;> first | omega | linarith
  unfold pooledTies; split_ifs at * <;> linarith [twice h]

theorem gap_exact (h : ℕ) : pooledTies h = balanced (2*h) + (h*h+6)/12 := by
  have e := rounding h; split at e <;> omega

theorem gap_unbounded (k : ℕ) : ∃ h ≥ 3, balanced (2*h) + k ≤ pooledTies h := by
  refine ⟨12*k+3,by omega,?_⟩
  rw [gap_exact]; have : 12*k ≤ (12*k+3)*(12*k+3) := by nlinarith
  omega

theorem gap_four : pooledTies 3 = 10 ∧ balanced (2*3) = 9 := by decide +kernel

/-- The minima are over original histograms and actual sound auditors. -/
theorem routing_penalty {X : Type} [Fintype X] [DecidableEq X] (q b d : ℕ)
    (hq : 4 ≤ q) (hw : q+2 ≤ Fintype.card X) :
    let h := q-1
    let n := 3*(Fintype.card X*(b+1)-1)-2*h
    IsLeast (outcomes (X := X) (Via (block .full) q .adaptive) b d n) (balanced (2*h)) ∧
    IsLeast (outcomes (X := X) (Via (block .coarse) q .adaptive) b d n) (pooledTies h) ∧
    pooledTies h = balanced (2*h) + (h*h+6)/12 := by
  intro h n
  have hh : 3 ≤ h := by unfold h; omega
  have D : deficit (Fintype.card T) (Fintype.card X) b n = 2*h := by
    have hm : Fintype.card X ≤ Fintype.card X*(b+1) := by nlinarith
    change 3*(Fintype.card X*(b+1)-1)-n = 2*h; unfold n h; omega
  have lift (v : Fidelity) (J : ℕ) (hj : IsLeast (plans (routed v (h+1)) (2*h)) J) :
      IsLeast (outcomes (X := X) (Via (block v) q .adaptive) b d n) J := by
    rw [minimum_iff (partition_exact _ _ _) (routed_mono v q) (routed_room v hw),D]
    rw [show h+1 = q by unfold h; omega] at hj; exact hj
  exact ⟨lift .full _ (full_min h hh),lift .coarse _ (pooled_min h hh),gap_exact h⟩
end Scheming.Mixed
