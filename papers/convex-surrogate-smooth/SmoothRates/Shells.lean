import SmoothRates.Tangent

/-!
# Tagged confidence shells

The experiment draws a question and a bit. For a distinguished question `j`
the magnitude of the bias is largest and belongs to a geometric band indexed
by the answer vector. There is no auxiliary outcome and every question counts.
-/

noncomputable section
open Set Module ConvexReports
open scoped Classical
namespace SmoothRates.Shells

variable {J : Type*}

abbrev Action (J : Type*) := J → Bool
abbrev Outcome (J : Type*) := J × Bool

def bit (x : ℝ) := decide (0 < x)
def answers (x : Vector J) (i : J) := bit (x i)

def contrast (J : Type*) : Vector J →ₗ[ℝ] Vector (Outcome J) where
  toFun x := fun y => if y.2 then x y.1 else -x y.1
  map_add' x z := by ext ⟨i,b⟩; cases b <;> simp [add_comm]
  map_smul' r x := by ext ⟨i,b⟩; cases b <;> simp

def base (J : Type*) : Vector (Outcome J) := fun _ => 1

def weights (x : Vector J) := base J + contrast J x

theorem yes (x : Vector J) (i : J) : weights x (i,true) = 1+x i := rfl
theorem no (x : Vector J) (i : J) : weights x (i,false) = 1 + -x i := rfl

def Cone (j : J) (x : Vector J) : Prop := 0 < |x j| ∧ ∀ i, |x i| ≤ |x j|

variable [Fintype J]

def radius (a : Action J) (n : ℕ) : ℝ :=
  (1/8 : ℝ) ^ (Nat.pair (Fintype.equivFin (Action J) a).val n + 1)

theorem small (a : Action J) (n : ℕ) : 0 < radius a n ∧ radius a n ≤ 1/8 := by
  refine ⟨by unfold radius; positivity, ?_⟩
  simpa only [radius,pow_one] using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/8:ℝ))
    (by norm_num) (show 1 ≤ Nat.pair (Fintype.equivFin (Action J) a).val n + 1 by omega)

theorem tiny (a : Action J) {ε : ℝ} (h : 0 < ε) : ∃ n, radius a n < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h (show (1/8:ℝ) < 1 by norm_num)
  exact ⟨n,(pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((Nat.right_le_pair _ _).trans (Nat.le_succ _))).trans_lt hn⟩

def band (a : Action J) (u : ℝ) := ∃ n, radius a n / 2 < |u| ∧ |u| < 3 * radius a n

theorem unique {a b : Action J} {u : ℝ} (ha : band a u) (hb : band b u) : a = b := by
  obtain ⟨m,ha,ha'⟩ := ha
  obtain ⟨n,hb,hb'⟩ := hb
  have order (x y : ℕ) (h : (1/8 : ℝ)^(x+1) / 2 < 3 * (1/8 : ℝ)^(y+1)) : y ≤ x := by
    by_contra! hn
    have hy := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
      (show x+1+1 ≤ y+1 by omega)
    rw [pow_succ _ (x+1)] at hy
    linarith [show (0:ℝ) < (1/8 : ℝ)^(x+1) by positivity]
  have he := le_antisymm (order _ _ (hb.trans ha')) (order _ _ (ha.trans hb'))
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.pair_eq_pair.mp he).1)

structure Law (j : J) where
  bias : Vector J
  largest : Cone j bias
  tagged : ∃ n, radius (answers bias) n ≤ |bias j| ∧ |bias j| ≤ 2 * radius (answers bias) n

variable {j : J}

def P (d : Law j) := weights d.bias

def err (x : Vector J) (a : Action J) (i : J) := if a i = answers x i then 0 else |x i|

def regret (x : Vector J) (a : Action J) := ∑ i, err x a i

def gap (d : Law j) := regret d.bias

theorem gap_nonneg (d : Law j) (a : Action J) : 0 ≤ gap d a := by
  exact Finset.sum_nonneg fun i _ => by unfold err; split <;> positivity

theorem bias_bound (d : Law j) (i : J) : |d.bias i| ≤ 1/4 := by
  obtain ⟨n,_,hu⟩ := d.tagged
  linarith [d.largest.2 i, (small (answers d.bias) n).2]

theorem full_support (d : Law j) (y : Outcome J) : 0 < P d y := by
  obtain ⟨i,b⟩ := y
  obtain ⟨h₁,h₂⟩ := abs_le.mp (bias_bound d i)
  cases b <;> simp only [P,no,yes] <;> linarith

theorem total (x : Vector J) : ∑ y, weights x y = 2 * Fintype.card J := by
  rw [Fintype.sum_prod_type]
  have e (i : J) : weights x (i,true) + weights x (i,false) = 2 := by rw [yes,no]; ring
  simp only [Fintype.sum_bool,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem regret_exact (x : Vector J) (a : Action J) :
    (∑ i, weights x (i,!a i)) - (∑ i, weights x (i,!answers x i)) = 2 * regret x a := by
  rw [← Finset.sum_sub_distrib,regret,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : 0 < x i
  · cases ha : a i <;> simp [answers,bit,err,ha,hx,yes,no,abs_of_pos hx]; ring
  · cases ha : a i <;> simp [answers,bit,err,ha,hx,yes,no,abs_of_nonpos (le_of_not_gt hx)]; ring

theorem scaled {x : Vector J} (h : Cone j x) (M : ℝ) :
    ∃ (d : Law j) (w : ℝ), M ≤ w ∧ 0 < w ∧ w • d.bias = x := by
  have hp := h.1
  have hM : 0 < |M|+1 := by positivity
  obtain ⟨n,hn⟩ := tiny (answers x) (div_pos hp hM)
  let r := radius (answers x) n
  let w := |x j| / r
  have hr : 0 < r := (small _ _).1
  have hw : 0 < w := div_pos hp hr
  let z := w⁻¹ • x
  have hz (i : J) : |z i| = w⁻¹ * |x i| := by simp [z,abs_mul,abs_of_pos hw]
  have hj : |z j| = r := by rw [hz]; unfold w; field_simp
  have ha : answers z = answers x := by
    ext i
    simp [answers,bit,z,mul_pos_iff_of_pos_left (inv_pos.mpr hw)]
  have hc : Cone j z := by
    refine ⟨hj ▸ hr, fun i => ?_⟩
    rw [hz i,hz j]; exact mul_le_mul_of_nonneg_left (h.2 _) (by positivity)
  refine ⟨⟨z,hc,?_⟩,w,?_,hw,smul_inv_smul₀ hw.ne' x⟩
  · rw [ha,hj]; exact ⟨n,le_rfl,show r ≤ 2*r by linarith⟩
  · have hh := (lt_div_iff₀ hM).mp hn
    apply (le_div_iff₀ hr).mpr
    change r * (|M| + 1) < _ at hh
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hr.le]

theorem rays {x : Vector J} (h : Cone j x) (i : J) (hi : x i ≠ 0)
    {B : Set (Action J)} (hB : ∀ a ∈ B, a i ≠ answers x i) :
    Repeats (P (j := j)) gap (base J) (contrast J x) B := by
  refine ⟨|x i|,abs_pos.mpr hi,fun M => ?_⟩
  obtain ⟨d,w,hM,hw,he⟩ := scaled h M
  refine ⟨d,w,hM,hw,by rw [P,weights,smul_add,← map_smul,he],fun a ha => ?_⟩
  have hx : w * d.bias i = x i := congrFun he i
  have hbit : answers d.bias i = answers x i := by
    simp [answers,bit,← hx,mul_pos_iff_of_pos_left hw]
  have hle : err d.bias a i ≤ gap d a := Finset.single_le_sum
    (fun _ _ => by unfold err; split <;> positivity) (Finset.mem_univ _)
  rw [err,if_neg (hbit ▸ hB a ha)] at hle
  rw [← hx,abs_mul,abs_of_pos hw]
  exact mul_le_mul_of_nonneg_left hle hw.le

/-- Every nonzero vector is a chord between two permitted directions with
opposite strict answers. This uses the distinguished coordinate itself when
all others vanish. -/
theorem chord (j : J) (v : Vector J) (hv : v ≠ 0) :
    ∃ x z : Vector J, ∃ i, v = x-z ∧ Cone j x ∧ Cone j z ∧ x i ≠ 0 ∧ z i ≠ 0 ∧
      answers x i ≠ answers z i := by
  let b : ℝ := ∑ i, |v i|
  have hb (i : J) : |v i| ≤ b := Finset.single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  let t := if ∃ i, i ≠ j ∧ v i ≠ 0 then b + 1 else 0
  let x (i : J) := (if i = j then t else 0) + v i / 2
  let z (i : J) := (if i = j then t else 0) - v i / 2
  have hx : v = x-z := by ext i; simp only [Pi.sub_apply,x,z]; ring
  have opp (i : J) (hi : v i ≠ 0) (he : (if i = j then t else 0) = 0) :
      x i ≠ 0 ∧ z i ≠ 0 ∧ answers x i ≠ answers z i := by
    rcases lt_or_gt_of_ne hi with h|h
    · have hh : x i < 0 := by unfold x; rw [he]; linarith
      have hk : 0 < z i := by unfold z; rw [he]; linarith
      exact ⟨hh.ne,hk.ne',by simp [answers,bit,hk,not_lt.mpr hh.le]⟩
    · have hh : 0 < x i := by unfold x; rw [he]; linarith
      have hk : z i < 0 := by unfold z; rw [he]; linarith
      exact ⟨hh.ne',hk.ne,by simp [answers,bit,hh,not_lt.mpr hk.le]⟩
  by_cases h : ∃ i, i ≠ j ∧ v i ≠ 0
  · obtain ⟨i,hij,hi⟩ := h
    have ht : t = b+1 := if_pos ⟨i,hij,hi⟩
    have hxj : b/2 < x j := by simp only [x,if_true,ht]; linarith [(abs_le.mp (hb j)).1]
    have hzj : b/2 < z j := by simp only [z,if_true,ht]; linarith [(abs_le.mp (hb j)).2]
    have hp : 0 ≤ b := (abs_nonneg _).trans (hb j)
    refine ⟨x,z,i,hx,⟨by linarith [le_abs_self (x j)],?_⟩,
      ⟨by linarith [le_abs_self (z j)],?_⟩,opp i hi (if_neg hij)⟩
    · intro k; by_cases he : k = j
      · exact he ▸ le_rfl
      · apply le_trans _ (le_abs_self (x j))
        simp only [x,if_neg he,if_true,zero_add,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact (div_le_div_of_nonneg_right (hb k) (by norm_num)).trans
          (by simpa [x] using hxj.le)
    · intro k; by_cases he : k = j
      · exact he ▸ le_rfl
      · apply le_trans _ (le_abs_self (z j))
        simp only [z,if_neg he,if_true,zero_sub,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact (div_le_div_of_nonneg_right (hb k) (by norm_num)).trans
          (by simpa [z,sub_eq_add_neg] using hzj.le)
  · have he (i : J) (hi : i ≠ j) : v i = 0 := by_contra fun hn => h ⟨i,hi,hn⟩
    have hj : v j ≠ 0 := fun h' => hv (funext fun i => if e : i = j then e ▸ h' else he _ e)
    have hh := opp j hj (by simp [t,h])
    refine ⟨x,z,j,hx,⟨abs_pos.mpr hh.1,?_⟩,⟨abs_pos.mpr hh.2.1,?_⟩,hh⟩
    · intro i; by_cases hi : i = j
      · exact hi ▸ le_rfl
      · simp [x,hi,he i hi]
    · intro i; by_cases hi : i = j
      · exact hi ▸ le_rfl
      · simp [z,hi,he i hi]

theorem center {U : Type*} {K : Loss (Outcome J) U} (hf : ∀ d : Law j, FiniteRisk K (P d)) :
    FiniteRisk K (base J) := by
  have neg {x : Vector J} (h : Cone j x) : Cone j (-x) := by simpa [Cone] using h
  let x : Vector J := fun _ => 1
  have hc : Cone j x := by simp [Cone,x]
  obtain ⟨d,w,_,hw,he⟩ := scaled hc 0
  obtain ⟨d',w',_,hw',he'⟩ := scaled (neg hc) 0
  obtain ⟨a,ha⟩ := hf d
  obtain ⟨a',ha'⟩ := hf d'
  refine ⟨(w*a + w'*a') / (w+w'),?_⟩
  rintro _ ⟨u,rfl⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left (ha (mem_range_self u)) hw.le)
    (mul_le_mul_of_nonneg_left (ha' (mem_range_self u)) hw'.le)
  rw [← risk_smul, ← risk_smul, ← risk_add] at h
  have hs : w • P d + w' • P d' = (w+w') • base J := by
    simp only [P,weights,smul_add,← map_smul,he,he',map_neg,add_smul]; abel
  rw [hs,risk_smul] at h
  exact (div_le_iff₀' (add_pos hw hw')).mpr h

theorem all_chords (j : J) : ∀ v : Vector J, v ≠ 0 → ∃ x z B, contrast J v = x-z ∧
    Repeats (P (j := j)) gap (base J) x B ∧ Repeats (P (j := j)) gap (base J) (-x) ∅ ∧
    Repeats (P (j := j)) gap (base J) z Bᶜ := by
  have neg {x : Vector J} (h : Cone j x) : Cone j (-x) := by simpa [Cone] using h
  intro v hv
  obtain ⟨x,z,i,he,hx,hz,hi,hk,hd⟩ := chord j v hv
  refine ⟨contrast J x,contrast J z,{a | a i ≠ answers x i},by rw [he,map_sub],
    rays hx i hi (fun _ h => h),?_,rays hz i hk (fun a h => ?_)⟩
  · rw [← map_neg]; exact rays (neg hx) i (neg_ne_zero.mpr hi) (by simp)
  · have ha : a i = answers x i := not_ne_iff.mp h
    exact ha ▸ hd

theorem lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {L : Loss (Outcome J) E} {φ : S → Action J} {c : ℝ}
    (hL : Domain.Sections S L) (ht : Transfer (P (j := j)) gap (Domain.within S L) φ c) :
    Fintype.card J ≤ finrank ℝ E := by
  rw [← finrank_pi ℝ]
  exact Tangent.rank hL (fun _ => one_pos) (center ht.finite) ht (contrast J) (all_chords j)

end SmoothRates.Shells
