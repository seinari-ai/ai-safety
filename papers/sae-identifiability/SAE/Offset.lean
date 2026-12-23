import SAE.Network

/-! Packing rays through an arbitrary intercept. Even a remote intercept
cannot create many cheap collisions: delete primaries touching its largest
dual coordinate, then compare along that coordinate before projecting. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Law I E) (F : Net J E)

abbrev tol : ℝ := 2/10^7

/-- Keep a common pivot even when multiple coordinates tie. -/
def Regular (w : I) (a : Row I) := (∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ tol) ∨
    (∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ |⟪P.L w,F.c⟫_ℝ|) ∧ ⟪P.L w,P.x a⟫_ℝ = 0

def Cheap (a : Row I) := F.cost low (P.x a) < 2*low

theorem accuracy {x : E} (h : F.cost low x < 2*low) (i : I) :
    |⟪P.L i,x⟫_ℝ - ⟪P.L i,F.c⟫_ℝ - ⟪P.L i,F.out x⟫_ℝ| ≤ tol := by
  have v := F.readErr P x i
  have nn : (0:ℝ) ≤ F.n x := by positivity
  unfold Net.cost low at h; unfold tol
  apply abs_le.mpr; constructor <;> nlinarith only [v,h,nn]

private theorem close {x c y u v t : ℝ} (hx : |x - c - u| ≤ tol) (hy : |y - c - v| ≤ tol)
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : u = t*v) : |x - t*y - (1-t)*c| ≤ 2*tol := by
  rw [show x - t*y - (1-t)*c = (x-c-u) - t*(y-c-v) by rw [he]; ring]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_nonneg ht]
  linarith only [hx, mul_le_mul_of_nonneg_left hy ht, mul_le_mul_of_nonneg_right hu (show 0 ≤ tol by norm_num [tol])]

theorem distinct {a b : Row I} {w : I} (ra : Regular P F w a) (rb : Regular P F w b)
    (ha : Cheap P F a) (hb : Cheap P F b) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : F.out (P.x a) = t • F.out (P.x b)) : a = b := by
  have h (i : I) := close (accuracy P F ha i) (accuracy P F hb i) ht hu
    (by rw [he, real_inner_smul_right])
  have k (i : I) : |(1-t)*⟪P.L i,F.c⟫_ℝ| ≤ 2*tol := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-t)]
    by_cases c : ∀ j, |⟪P.L j,F.c⟫_ℝ| ≤ tol
    · nlinarith only [c i,ht,abs_nonneg ⟪P.L i,F.c⟫_ℝ,show 0 ≤ tol by norm_num [tol]]
    have v := h w
    obtain ⟨m,ma⟩ := ra.resolve_left c
    rw [ma,(rb.resolve_left c).2,mul_zero,sub_zero,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1-t)] at v
    exact (mul_le_mul_of_nonneg_left (m i) (by linarith : 0 ≤ 1-t)).trans v
  have d (i : I) : |⟪P.L i,P.x a⟫_ℝ - t * ⟪P.L i,P.x b⟫_ℝ| ≤ 4*tol := by
    have a' := abs_le.mp (h i); have b' := abs_le.mp (k i)
    apply abs_le.mpr; constructor <;> linarith only [a',b']
  have m := d a.1; rw [P.main] at m
  have eq : a.1 = b.1 := by
    by_contra bad
    have v := mul_le_mul_of_nonneg_left (P.other b _ bad) ht
    unfold tol at m; linarith only [(abs_le.mp m).2, v, hu]
  rw [eq,P.main] at m
  have n := d (P.next a.1); rw [P.minor,eq,P.minor] at n
  apply Prod.ext eq; by_contra bad
  have u := P.sep b.1 a.2 b.2 bad
  have v := mul_le_mul_of_nonneg_left (P.bound b.1 b.2).2 (sub_nonneg.mpr hu)
  have g := mul_nonneg (sub_nonneg.mpr hu) (P.bound b.1 b.2).1
  unfold tol at n m
  apply (not_lt_of_ge u); rw [abs_lt]; constructor <;> linarith only [v,g,hu,abs_le.mp m,abs_le.mp n]

theorem regularHot {a : Row I} {w : I} (ra : Regular P F w a)
    (ha : Cheap P F a) : F.n (P.x a) = 1 := by
  have hp : F.n (P.x a) ≠ 0 := by
    intro hz
    have v (i : I) := accuracy P F ha i
    simp only [F.blank hz,inner_zero_right,sub_zero] at v
    have k : |⟪P.L a.1,F.c⟫_ℝ| ≤ tol := by
      rcases ra with c|⟨m,u⟩
      · exact c _
      have s := v w
      rw [u,zero_sub,abs_neg] at s; exact (m _).trans s
    have s := v a.1; rw [P.main] at s
    unfold tol at k s; linarith only [abs_le.mp k,abs_le.mp s]
  by_contra h
  have h2 : (2:ℝ) ≤ F.n (P.x a) := by exact_mod_cast (show 2 ≤ F.n (P.x a) by omega)
  unfold Cheap Net.cost low at ha; linarith only [F.nonneg (P.x a),ha,h2]

theorem pack (w : I) (T : Finset (Row I)) (hs : ∀ a ∈ T, Regular P F w a ∧ Cheap P F a) :
    T.card ≤ Fintype.card J := by
  classical
  have witness (a) (h : a ∈ T) := F.hot (regularHot P F (hs a h).1 (hs a h).2)
  choose u hu using witness
  have inj (a b) (ha : a ∈ T) (hb : b ∈ T) (eq : u a ha = u b hb)
      (le : F.z (P.x a) (u a ha) ≤ F.z (P.x b) (u b hb)) : a = b := by
    have ua := hu a ha; have ub := hu b hb
    apply distinct P F (hs a ha).1 (hs b hb).1 (hs a ha).2 (hs b hb).2
      (div_nonneg ua.2.1.le ub.2.1.le) ((div_le_one ub.2.1).mpr le)
    rw [ua.2.2,ub.2.2,smul_smul,div_mul_cancel₀ _ ub.2.1.ne',eq]
  let f : T → J := fun a => u a.1 a.2
  have hi : Function.Injective f := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ e
    apply Subtype.ext
    rcases le_total (F.z (P.x a) (u a ha)) (F.z (P.x b) (u b hb)) with k|k
    · exact inj a b ha hb e k
    · exact (inj b a hb ha e.symm k).symm
  simpa using Fintype.card_le_of_injective f hi

theorem lowPos : 0 < low := by norm_num [low]

theorem rowFloor (w : I) (d : Row I → ℝ) (hd : ∀ a, 0 ≤ d a)
    (hr : ∀ a, ¬ Regular P F w a → 2*low ≤ d a) :
    (130 * Fintype.card I - Fintype.card J) * low ≤
    (∑ a : Row I, F.cost low (P.x a)) + ∑ a, d a := by
  classical
  let T := univ.filter fun a => Regular P F w a ∧ Cheap P F a
  have ht := pack P F w T (fun _ ha => (mem_filter.mp ha).2)
  have price (a : Row I) : 2*low ≤ F.cost low (P.x a) + d a + if a ∈ T then low else 0 := by
    by_cases ra : Regular P F w a
    · by_cases ha : Cheap P F a
      · rw [if_pos (show a ∈ T by simp [T,ra,ha]), Net.cost, regularHot P F ra ha, Nat.cast_one]
        linarith only [hd a,F.nonneg (P.x a)]
      · rw [if_neg (show a ∉ T by simp [T,ha])]; unfold Cheap at ha; linarith [hd a]
    · rw [if_neg (show a ∉ T by simp [T,ra])]
      linarith [hr a ra, F.price lowPos.le (P.x a)]
  have s := sum_le_sum (s:=univ) (fun a _ => price a)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter,filter_mem_eq_inter,univ_inter] at s
  simp only [sum_const,card_univ,nsmul_eq_mul,Row,Fintype.card_prod,Fintype.card_option,R,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at s
  linarith only [s,mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ Fintype.card J by exact_mod_cast ht) lowPos.le]

theorem pin (width : Fintype.card J ≤ Fintype.card I + 1)
    (fit : risk P F low ≤ 130 * Fintype.card I * low + low/2) :
    F.n 0 = 0 ∧ (∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ tol) ∧
    (130 * Fintype.card I - Fintype.card J) * low ≤ ∑ a : Row I, F.cost low (P.x a) := by
  classical
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset I) (fun i => |⟪P.L i,F.c⟫_ℝ|)
    (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by have := P.size; omega)))
  rw [risk,total] at fit
  have oc : F.cost low 0 < low := by
    by_contra! h
    let d (a : Row I) := (if a.1 = w then 2*low else 0) + (if a.1 = P.next.symm w then 2*low else 0)
    have hd (a : Row I) : 0 ≤ d a := by unfold d; split_ifs <;> linarith [lowPos]
    have hr (a : Row I) (u : ¬ Regular P F w a) : 2*low ≤ d a := by
      have v : a.1 = w ∨ a.1 = P.next.symm w := by
        by_contra! e
        exact u (.inr ⟨fun i => hw i (mem_univ _),P.miss a w e.1.symm
          (by intro k; exact e.2 (by rw [k,Equiv.symm_apply_apply]))⟩)
      unfold d; split_ifs <;> first | tauto | linarith [lowPos]
    have r := rowFloor P F w d hd hr
    have s : ∑ a, d a = 260*low := by
      rw [Fintype.sum_prod_type]; simp only [d, R, sum_add_distrib]
      simp; ring
    rw [s] at r
    have cap : (Fintype.card J:ℝ) ≤ Fintype.card I + 1 := by exact_mod_cast width
    have nn := sum_nonneg (s:=univ) (fun i _ => F.price lowPos.le (P.D i))
    have cap2 := mul_le_mul_of_nonneg_right cap lowPos.le
    have hl := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 32*Fintype.card I by positivity)
    have hm := mul_le_mul_of_nonneg_right P.m lowPos.le
    unfold low at cap2 hl hm fit r nn
    linarith only [cap2,hl,hm,fit,r,nn]
  have hn : F.n 0 = 0 := by
    by_contra e
    have s : (1:ℝ) ≤ F.n 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    unfold Net.cost at oc; linarith [F.nonneg 0,mul_le_mul_of_nonneg_left s lowPos.le]
  have c (i : I) : |⟪P.L i,F.c⟫_ℝ| ≤ tol := by
    have h := accuracy P F (x:=0) (by linarith [lowPos]) i
    simpa [F.blank hn] using h
  refine ⟨hn,c,?_⟩
  simpa using rowFloor P F w (fun _ => 0) (fun _ => le_rfl) (fun _ u => (u (.inl c)).elim)

theorem minPrice (c : ∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ tol) (a : Row I) : low ≤ F.cost low (P.x a) := by
  by_cases h : Cheap P F a
  · rw [Net.cost,regularHot P F (w:=a.1) (.inl c) h, Nat.cast_one]; linarith [F.nonneg (P.x a)]
  · unfold Cheap at h; linarith [lowPos]

theorem floor (width : Fintype.card J ≤ Fintype.card I + 1) :
    (131 * Fintype.card I - Fintype.card J) * low ≤ risk P F low ∨
    130 * Fintype.card I * low + low/2 < risk P F low := by
  by_cases fit : risk P F low ≤ 130 * Fintype.card I * low + low/2
  · obtain ⟨_,c,r⟩ := pin P F width fit
    have a := sum_le_sum (s:=univ) (fun i _ => minPrice P F c (i,none))
    simp only [P.anchor,sum_const,card_univ,nsmul_eq_mul] at a
    left; rw [risk,total]; linarith only [a,r,mul_nonneg
      (show 0 ≤ 32*(Fintype.card I:ℝ) by positivity) (F.price lowPos.le 0)]
  · exact .inr (not_le.mp fit)
end SAE.Graph
