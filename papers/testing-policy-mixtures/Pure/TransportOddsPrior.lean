import Pure.TransportUnequal
import Pure.TransportOddsMass

namespace TransportGame.Pool.Odds
open Finset Tape
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {s t ε α N : ℝ} {n r T h : ℕ}

def clean (s t ε : ℝ) (b : Bool) (u : I → Option Bool) := Tape.norm (panel s t ε b (fix t u))

theorem repair {E : ℝ} (hs : 0 < s) (st : s ≤ t) (len : (Fintype.card I:ℝ)*s = 1)
    (he : 0 < ε) (le : ε ≤ 1/4) (pe : 0 < E) (ue : E ≤ 1/3) (size : 512*T ≤ n) (sz : 512*h ≤ r)
    (f : (Fin T → I × Bool) → (Fin h → I × Bool) → ℝ) (hf : ∀ u v, f u v ∈ Set.Icc (0:ℝ) 1) (u : I → Option Bool) :
    ∀ (b : Bool) (z : ℝ), 0 ≤ z → (1/2 < load t u → 1 ≤ z) →
    let P := clean s t ε false u; let Q := clean s t E b u
    avg (iid P T) (fun x => avg (iid Q h) (f x)) -
      avg (tape (panel s t ε false u) (panel s t E b u) n r) (extract n r T h f) ∈ Set.Icc (-z) (1/32+z) := by
  intro b z nz hz
  have nn {e : ℝ} (p : 0 < e) (l : e ≤ 1/3) (b : Bool) (v : I → Option Bool) (i : I) (x : Bool) : 0 ≤ panel s t e b v i x :=
    bin_third hs (hs.trans_le st) p l b (v i) x
  have ok (e : ℝ) (b : Bool) : Tape.total (panel s t e b (fix t u)) ∈ Set.Icc (1/4:ℝ) 2 := by
    have z := total_mem (ε := e) hs st len (fixed (t := t) u) b
    constructor <;> linarith [z.1,z.2]
  have gap (b : Bool) := extract_gap (nn he (by linarith) false _) (nn pe ue b _) (ok ε false) (ok E b) size sz hf
  let g := fun (b : Bool) (v : I → Option Bool) => avg (tape (panel s t ε false v) (panel s t E b v) n r) (extract n r T h f)
  have mem (b : Bool) (v : I → Option Bool) : g b v ∈ Set.Icc (0:ℝ) 1 := by
    have w := tape_mem (nn he (by linarith) false v) (nn pe ue b v) n r
    exact ⟨(avg_const w 0).symm.le.trans (avg_le w (fun x => (extract_mem hf x).1)),
      (avg_le w (fun x => (extract_mem hf x).2)).trans_eq (avg_const w 1)⟩
  have v : g b (fix t u)-g b u ∈ Set.Icc (-z) z := by
    by_cases h : load t u ≤ 1/2
    · rw [fix,if_pos h,sub_self]; constructor <;> linarith
    · have c := hz (lt_of_not_ge h)
      constructor <;> linarith only [c,(mem b (fix t u)).2,(mem b (fix t u)).1,(mem b u).1,(mem b u).2]
  dsimp only [clean]; unfold g at v; constructor <;> linarith only [v.1,v.2,(gap b).2,(gap b).1]

omit [DecidableEq I] in
theorem convert_clean (s t ε : ℝ) (u : I → Option Bool) (f : I × Bool → ℝ) :
    avg (clean s t ε true u) f = avg (clean s t ε false u) (fun x => f (x.1,!x.2)) := by
  have eq : Tape.total (panel s t ε true (fix t u)) = Tape.total (panel s t ε false (fix t u)) := by
    refine sum_congr rfl fun i _ => ?_; unfold panel; cases fix t u i <;> simp only [bin,bias_sum]
  simp only [clean,avg,Tape.norm,eq,Fintype.sum_prod_type,Fintype.sum_bool]
  refine sum_congr rfl fun i _ => ?_
  unfold panel; rcases fix t u i with _|(_|_) <;> simp [bin,bias,add_comm]

theorem unequal_bins (hn : 1 ≤ N) (card : (Fintype.card I:ℝ) = N) (hs : s = 1/N) (st : s ≤ t) (tu : t ≤ 1)
    (he : 0 < ε) (le : ε ≤ 1/4) (time : (n:ℝ)*(t-s) ≤ 1)
    (time' : (r:ℝ)*(t-s) ≤ 1) (tiny : (n:ℝ)*ε^2*s^2/t ≤ 1/18) (tr : (r:ℝ)*ε^2*s^2/t ≤ 1/18)
    (small : 10^14*N^2*t*((n:ℝ)*ε^2*s^2/t)*((r:ℝ)*ε^2*s^2/t) ≤ 1) (a : α = 1/(128*N*t))
    (size : 512*T ≤ n) (sz : 512*h ≤ r) :
    Unequal (joint (fun _ : I => prior α)) (clean s t ε false) (clean s t ε true) (fun x => (x.1,!x.2)) T h ε (1/4) := by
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
  have gap := mix_bound hn card hs st tu he le time time' tiny tr small a (extract n r T h f) (extract_mem hf)
  have cost : avg (joint (fun _ : I => prior α)) (load t) = 1/128 := by
    rw [expected_load ap au,card,a]; field_simp
  have nn (u : I → Option Bool) : 0 ≤ 2*load t u :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by unfold weight; split <;> positivity)
  have cmp (b : Bool) (u : I → Option Bool) := repair sp st len he le he (by linarith) size sz f hf u b _ (nn u) (by intro; linarith)
  have z := avg_le w (fun u => (cmp false u).2)
  have v := avg_le w (fun u => (cmp true u).1)
  have one := avg_const w (1/32)
  simp only [avg,mul_sub,mul_add,mul_neg,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    mul_left_comm _ (2:ℝ) _,← mul_sum] at gap z v cost one ⊢
  linarith only [gap,z,v,cost,one]

#print axioms unequal_bins
end
end TransportGame.Pool.Odds
