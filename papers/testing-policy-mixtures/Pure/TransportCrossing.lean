import Pure.TransportSplitSum

/-! The sign of the count difference attains the variation distance between
an ordered pair of binomial laws and its swap. Compare it with the common-band
statistic to bound the monotone gradient down to arbitrarily small gaps. -/
namespace TransportGame.Pool.Crossing
open Finset Real SplitScore
open scoped Classical
noncomputable section
variable {n : ℕ} {p q : ℝ}

abbrev Word (n : ℕ) := Fin n → Bool

def bit (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem valid (hp : p ∈ Set.Icc (0:ℝ) 1) : bit p ∈ stdSimplex ℝ Bool := by
  refine ⟨fun b => ?_,?_⟩
  · cases b <;> simp [bit,hp.1,sub_nonneg.mpr hp.2]
  · simp [bit]

def cnt (u : Word n) := (univ.filter fun i => u i = true).card

theorem mass (p : ℝ) (u : Word n) : iid (bit p) n u = p^cnt u * (1-p)^(n-cnt u) := by
  simp only [iid,joint,bit,prod_ite,prod_const,cnt]
  have h := card_filter_add_card_filter_not (s:=univ) (fun i => u i = true)
  rw [card_univ,Fintype.card_fin] at h
  congr 2; omega

theorem mlr (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (ord : q ≤ p)
    (u v : Word n) (h : cnt v ≤ cnt u) :
    iid (bit p) n v * iid (bit q) n u ≤ iid (bit p) n u * iid (bit q) n v := by
  have hu : cnt u ≤ n := by unfold cnt; exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have e := pow_le_pow_left₀ (mul_nonneg hq.1 (sub_nonneg.mpr hp.2))
    (show q*(1-p) ≤ p*(1-q) by linarith) (cnt u-cnt v)
  have f := mul_le_mul_of_nonneg_left e (show 0 ≤ p^cnt v * q^cnt v * (1-p)^(n-cnt u) * (1-q)^(n-cnt u) by
    have := hp.1; have := hq.1; have := sub_nonneg.mpr hp.2; have := sub_nonneg.mpr hq.2; positivity)
  rw [mul_pow,mul_pow] at f
  simp only [mass]
  have a (x : ℝ) : x^cnt u = x^cnt v * x^(cnt u-cnt v) := by rw [← pow_add,Nat.add_sub_of_le h]
  have b (x : ℝ) : x^(n-cnt v) = x^(n-cnt u) * x^(cnt u-cnt v) := by rw [← pow_add]; congr 1; omega
  rw [a p,a q,b (1-p),b (1-q)]
  convert f using 1 <;> first | rfl | ring1

def compareCount (u v : Word n) : ℝ := if cnt v < cnt u then 1 else if cnt u < cnt v then -1 else 0

def gradient (n : ℕ) (p q : ℝ) := avg (iid (bit p) n) (fun u => avg (iid (bit q) n) (compareCount u))

private theorem swap (u v : Word n) : compareCount u v = -compareCount v u := by
  unfold compareCount; split_ifs <;> norm_num; omega

theorem optimal (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (ord : q ≤ p)
    (F : Word n → ℝ) (r : ℝ) (hF : ∀ u, F u ∈ Set.Icc (0:ℝ) r) :
    avg (iid (bit p) n) F - avg (iid (bit q) n) F ≤ r * gradient n p q := by
  let P := iid (bit p) n
  let Q := iid (bit q) n
  have z (u v : Word n) : (P u * Q v - P v * Q u)*(F u-F v) ≤
      (P u * Q v - P v * Q u)*(r*compareCount u v) := by
    rcases lt_trichotomy (cnt v) (cnt u) with h|h|h
    · rw [compareCount,if_pos h,mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith [(hF u).2,(hF v).1]) (sub_nonneg.mpr (mlr hp hq ord u v h.le))
    · have e : P u * Q v = P v * Q u := le_antisymm (mlr hp hq ord v u h.ge) (mlr hp hq ord u v h.le)
      simp [e]
    · rw [compareCount,if_neg (not_lt.mpr h.le),if_pos h]
      exact mul_le_mul_of_nonpos_left (by linarith [(hF u).1,(hF v).2]) (sub_nonpos.mpr (mlr hp hq ord v u h.le))
  let G (u v : Word n) := P u * Q v * (F u - F v - r*compareCount u v)
  have a (u v : Word n) : G u v + G v u ≤ 0 := by
    unfold G; rw [swap v u]; linarith only [z u v]
  have b := sum_le_sum (s:=univ) (fun u _ => sum_le_sum (s:=univ) (fun v _ => a u v))
  simp only [sum_add_distrib,sum_const_zero] at b
  rw [sum_comm (f:=fun u v => G v u)] at b
  have pp : ∑ u, P u = 1 := (joint_mem (P:=fun _ : Fin n => bit p) (fun _ => valid hp)).2
  have qq : ∑ u, Q u = 1 := (joint_mem (P:=fun _ : Fin n => bit q) (fun _ => valid hq)).2
  have c : (∑ u, ∑ v, G u v) = avg P F - avg Q F - r*gradient n p q := by
    change _ = _ - r*avg P (fun u => avg Q (compareCount u))
    simp only [G,avg,mul_sub,sum_sub_distrib,mul_sum]
    have l (u : Word n) : ∑ v, P u*Q v*F u = P u*F u := by rw [← sum_mul,← mul_sum,qq,mul_one]
    have m : (∑ u, ∑ v, P u*Q v*F v) = ∑ v, Q v*F v := by
      rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [← sum_mul,← sum_mul,pp,one_mul]
    simp_rw [l,m]; congr 1; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  change avg P F - avg Q F ≤ _; linarith only [b,c]

theorem signal (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (ord : q < p) (n : ℕ) :
    (n:ℝ)*(p-q) ≤ 2*(2+4*√((n:ℝ)*(p+q))+(n:ℝ)*(p-q))*gradient n p q := by
  let F (u : Word n) := ∑ k ∈ band n p q, above true k u
  have h : (n:ℝ)*(p-q)/2 ≤ avg (iid (bit p) n) F - avg (iid (bit q) n) F :=
    band_gap (valid hp) (valid hq) true ord n
  have a (u : Word n) : F u ∈ Set.Icc (0:ℝ) (2+4*√((n:ℝ)*(p+q))+(n:ℝ)*(p-q)) := by
    constructor
    · exact sum_nonneg fun k _ => by unfold above; split <;> norm_num
    · apply le_trans _ (band_size (n:=n) ord.le)
      simpa using (sum_le_sum (s:=band n p q) (fun k _ => show above true k u ≤ 1 by unfold above; split <;> norm_num))
  linarith only [h,optimal hp hq ord.le F _ a]

theorem reverse (n : ℕ) (p q : ℝ) : gradient n q p = -gradient n p q := by
  unfold gradient avg; simp only [mul_sum,← sum_neg_distrib]
  rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun v _ => ?_
  rw [swap v u]; ring

theorem along (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((n:ℝ)*|p-q|)^2*t ≤ 16*(1+√((n:ℝ)*(p+q))+(n:ℝ)*|p-q|)*
      ((n:ℝ)*(p-q)*gradient n (q+t*(p-q)) q) := by
  let r := q+t*(p-q)
  have hr : r ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> unfold r <;> nlinarith [ht.1, ht.2, hp.1,hp.2,hq.1,hq.2]
  have b : √((n:ℝ)*(r+q)) ≤ 2*√((n:ℝ)*(p+q)) := by
    have l : r+q ≤ 4*(p+q) := by unfold r; nlinarith [ht.1, ht.2,hp.1,hq.1]
    have z := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) n))
    rwa [mul_left_comm (n:ℝ) 4,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at z
  let D := 16*(1+√((n:ℝ)*(p+q))+(n:ℝ)*|p-q|)
  have c : 2*(2+4*√((n:ℝ)*(r+q))+(n:ℝ)*|r-q|) ≤ D := by
    have eq : |r-q| = t*|p-q| := by unfold r; rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
    have e := mul_le_mul_of_nonneg_left (show |r-q| ≤ |p-q| by rw [eq]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2) (Nat.cast_nonneg (α:=ℝ) n)
    unfold D; linarith only [b,e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (abs_nonneg (p-q))]
  have pos {a b : ℝ} (ab : a < b) (u : a ∈ Set.Icc (0:ℝ) 1) (v : b ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ gradient n b a := by
    have h := sub_pos.mpr ab
    exact nonneg_of_mul_nonneg_right ((show 0 ≤ (n:ℝ)*(b-a) by positivity).trans (signal v u ab n)) (by positivity)
  change _ ≤ D*((n:ℝ)*(p-q)*gradient n r q)
  rw [mul_pow,sq_abs]
  rcases lt_trichotomy q r with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h)] at c
    have z := (signal hr hq h n).trans (mul_le_mul_of_nonneg_right c (pos h hq hr))
    have hpq : 0 ≤ p-q := by unfold r at h; nlinarith [ht.1]
    have e := mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)*(p-q) by positivity)
    unfold r at *; linarith only [e]
  · rw [← h,show gradient n q q = 0 by linarith only [reverse n q q]]
    have e : t*(p-q) = 0 := by unfold r at h; linarith
    linear_combination (n:ℝ)^2*(p-q)*e
  · rw [abs_sub_comm r q,abs_of_pos (sub_pos.mpr h),add_comm r q] at c
    have z := (signal hq hr h n).trans (mul_le_mul_of_nonneg_right c (pos h hr hq))
    rw [reverse n r q] at z
    have hpq : 0 ≤ q-p := by unfold r at h; nlinarith [ht.1]
    have e := mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)*(q-p) by positivity)
    unfold r at *; linarith only [e]

variable {I : Type} [Fintype I] {w t : I → ℝ}

def area (n : ℕ) (w t : I → ℝ) (p q : ℝ) :=
  avg w (fun i => (n:ℝ)*(p-q)*gradient n (q+t i*(p-q)) q)

theorem quadrature (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (hw : w ∈ stdSimplex ℝ I) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (h : 1/2 ≤ avg w t) :
    ((n:ℝ)*|p-q|)^2 ≤ 32*(1+√((n:ℝ)*(p+q))+(n:ℝ)*|p-q|)*area n w t p q := by
  have z := avg_le hw (fun i => along hp hq n (ht i))
  rw [avg_scale,avg_scale] at z
  unfold area; linarith only [z,mul_le_mul_of_nonneg_left h (sq_nonneg ((n:ℝ)*|p-q|))]

open Categorical in
theorem total {D : Type} [Fintype D] {p q : D → ℝ} {ε : ℝ}
    (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (hn : 0 < n) (he : 0 < ε)
    (gap : ε ≤ tv p q) (hw : w ∈ stdSimplex ℝ I) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (h : 1/2 ≤ avg w t) :
    Pool.signal (Fintype.card D) ε n ≤ 512 * ∑ a, area n w t (p a) (q a) := by
  have unit {r : D → ℝ} (hr : r ∈ stdSimplex ℝ D) (a : D) : r a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hr.1 a,(single_le_sum (s:=univ) (fun i _ => hr.1 i) (mem_univ a)).trans_eq hr.2⟩
  have b (a : D) := quadrature (unit hp a) (unit hq a) n hw ht h
  exact sum_signal hp hq hn he gap _ (fun a => nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (b a)) (by positivity)) b

#print axioms signal
#print axioms total
end
end TransportGame.Pool.Crossing
