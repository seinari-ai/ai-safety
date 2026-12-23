import Pure.TransportHard
import Pure.TransportOddsTail

/-! The finite prior with a multiplicative price for rare events. An
unsuccessful extraction has value zero, so the price applies to repairs
but never to a failed extraction. -/
namespace TransportGame.Pool
open Finset Real Tape
open scoped Classical
noncomputable section
namespace Odds
variable {I : Type} [Fintype I] [DecidableEq I] {s t ε α N : ℝ} {n r T h : ℕ}

private theorem combine {x y X Y z L : ℝ} (hl : 8 ≤ L) (lo : x-X ≤ 1/32+z) (hi : -z ≤ y-Y)
    (raw : X ≤ 1/16 + exp (L/2)*Y) (tail : z ≤ exp (-(7*L/8))) :
    x ≤ 1/4 + exp (L/2)*y := by
  have a : exp (L/2)*z ≤ exp (-3) := by
    refine (mul_le_mul_of_nonneg_left tail (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]; linarith
  have b : z ≤ exp (-3) := tail.trans (exp_le_exp.mpr (by linarith))
  have c : exp (-3) ≤ 1/16 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    rw [show (3:ℝ) = 1+1+1 by norm_num,exp_add,exp_add]
    have h : (8/3:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    linarith only [pow_le_pow_left₀ (by norm_num) h 3]
  linarith only [a,b,c,lo,raw,mul_le_mul_of_nonneg_left hi (exp_pos (L/2)).le]

theorem confident_bins {L : ℝ} (hl : 8 ≤ L) (tl : t*L ≤ 1) (hn : 1 ≤ N) (card : (Fintype.card I:ℝ) = N) (hs : s = 1/N) (st : s ≤ t) (tu : t ≤ 1)
    (he : 0 < ε) (le : ε ≤ 1/4) (time : (n:ℝ)*(t-s) ≤ 1)
    (time' : (r:ℝ)*(t-s) ≤ 1) (tiny : (n:ℝ)*ε^2*s^2/t ≤ 1/18) (tr : (r:ℝ)*ε^2*s^2/t ≤ 1/18)
    (small : 10^14*N^2*t*((n:ℝ)*ε^2*s^2/t)*((r:ℝ)*ε^2*s^2/t) ≤ L) (a : α = 1/(128*N*t))
    (size : 512*T ≤ n) (sz : 512*h ≤ r) :
    Confident (joint (fun _ : I => prior α)) (clean s t ε false) (clean s t ε true) (fun x => (x.1,!x.2)) T h ε L := by
  have np : 0 < N := by linarith
  have sp : 0 < s := by rw [hs]; positivity
  have tp := sp.trans_le st
  have len : (Fintype.card I:ℝ)*s = 1 := by rw [card,hs]; field_simp
  have ap : 0 < α := by rw [a]; positivity
  have au : α ≤ 1 := by rw [hs] at st; rw [a,div_le_iff₀ (by positivity)]; linarith only [(div_le_iff₀ np).mp st]
  have w := joint_mem (fun _ : I => prior_mem ap au)
  have laws (b : Bool) (u : I → Option Bool) : clean s t ε b u ∈ stdSimplex ℝ (I × Bool) :=
    norm_mem (fun i => bin_nn sp tp he le b (fix t u i))
      (zero_lt_one.trans_le (total_mem sp st len (fixed u) b).1)
  refine ⟨w,laws false,laws true,fun u => far sp st len he (fixed u),convert_clean s t ε,?_⟩
  intro f hf
  let W := joint (fun _ : I => prior α)
  let Z := penalty (I := I) t
  have nz (u : I → Option Bool) : 0 ≤ Z u := (exp_pos _).le
  have bad (u : I → Option Bool) (big : 1/2 < load t u) : 1 ≤ Z u := by
    unfold Z penalty; apply one_le_exp; rw [div_mul_eq_mul_div,← sub_div]; exact div_nonneg (by linarith) tp.le
  have tail : avg W Z ≤ exp (-(7*L/8)) := penalty_le tp tl (by rw [card,a]) (by rw [card]; exact np)
  let F := extract n r T h f
  let A (b : Bool) (u : I → Option Bool) := avg (iid (clean s t ε false u) T) (fun x => avg (iid (clean s t ε b u) h) (f x))
  let R (b : Bool) (u : I → Option Bool) := avg (tape (panel s t ε false u) (panel s t ε b u) n r) F
  have err (b : Bool) : avg W (A b) - avg W (R b) ∈ Set.Icc (-avg W Z) (1/32+avg W Z) := by
    have c (u : I → Option Bool) : A b u - R b u ∈ Set.Icc (-Z u) (1/32+Z u) :=
      repair sp st len he le he (by linarith) size sz f hf u b _ (nz u) (bad u)
    have l := avg_le w (fun u => (c u).1)
    have v := avg_le w (fun u => (c u).2)
    have k := avg_const w (1/32)
    unfold W
    simp only [avg,mul_sub,mul_neg,mul_add,sum_neg_distrib,sum_sub_distrib,sum_add_distrib] at l v k ⊢
    exact ⟨l,by rw [← k]; exact v⟩
  have eq (b : Bool) : avg W (R b) = avg (joint (fun _ : I => law s t ε α n r b)) F :=
    mixture (prior α) (fun i => pair (iid (flag (bin s t ε false i)) n) (iid (flag (bin s t ε b i)) r)) F
  have cmp (b : Bool) : avg W (A (!b)) ≤ 1/4 + exp (L/2)*avg W (A b) := by
    refine combine hl (err (!b)).2 (err b).1 ?_ tail
    rw [eq,eq]
    refine product_affine (law_mem sp tp he le ap au _) (law_mem sp tp he le ap au _) (fun x => ?_) hl ?_ F (extract_mem hf)
    · exact lt_of_lt_of_le (mul_pos ap (mul_pos (heavy_pos tp _) (heavy_pos tp _))) (floor_mass sp tp he le ap au b x)
    · rw [card]; exact small_chi b hn hs st tu he le time time' tiny tr small a
  exact ⟨cmp false,cmp true⟩

#print axioms confident_bins
end Odds

theorem confident_prior : ∃ c : ℝ, 0 < c ∧ ∀ (D : Type) [Fintype D] [Nontrivial D]
    (K L ε : ℝ) (T h : ℕ), 1 ≤ K → 8 ≤ L → K*L ≤ (↑(Fintype.card D / 2 : ℕ):ℝ) → 0 < ε → ε ≤ 1/4 →
    (T:ℝ) ≤ c * goalScale (K*L) (Fintype.card D) ε → (h:ℝ) ≤ 16*T/K → L ≤ T →
    ∃ (m : ℕ) (w : Fin m → ℝ) (p q : Fin m → D → ℝ) (flip : D → D),
      Confident w p q flip T h ε L := by
  obtain ⟨c,hc,rate⟩ := Odds.rateL
  refine ⟨c,hc,?_⟩
  intro D d nt K L ε T h hk hl kn he le cap thin lt
  let k := Fintype.card D / 2
  let N := (k:ℝ)
  have two := Fintype.one_lt_card (α := D)
  have a : 1 ≤ N := (one_le_mul_of_one_le_of_one_le hk (show 1 ≤ L by linarith)).trans kn
  have b : N ≤ Fintype.card D := by unfold N; exact_mod_cast (show k ≤ Fintype.card D by unfold k; omega)
  have l : (Fintype.card D:ℝ) ≤ 3*N := by unfold N; exact_mod_cast (show Fintype.card D ≤ 3*k by unfold k; omega)
  obtain ⟨t,st,tu,tl,time,time',tiny,tr,small⟩ := rate _ N K L ε T h a b l hk (by linarith) kn he le cap thin lt
  have size : Fintype.card (Fin k × Bool) ≤ Fintype.card D := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; unfold k; omega
  have z := Odds.confident_bins (I := Fin k) hl tl a (by simp [N]) rfl st tu he le
    (n := 512*T) (r := 512*h) (by push_cast; exact time) (by push_cast; exact time')
    (by push_cast; exact tiny) (by push_cast; exact tr) (by push_cast; exact small) rfl
    (T := T) (h := h) le_rfl le_rfl
  exact z.embed size

#print axioms confident_prior
end
end TransportGame.Pool
