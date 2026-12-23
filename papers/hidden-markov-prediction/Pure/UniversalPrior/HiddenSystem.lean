import Pure.UniversalPrior.HiddenPeriod
import Pure.UniversalPrior.HiddenSupport
import Pure.UniversalPrior.HiddenReserve
import Pure.UniversalPrior.FiniteCell
import Pure.UniversalPrior.Masked

/-! Build the replay mask from a reachable recurrent split. The live row
uses support alone. Both output probabilities are bounded below on the
reserved subfamily, without any computation of a posterior threshold. -/
namespace UniversalPrior.Hidden
open Weak Primrec Filter
open scoped Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

private theorem row_eff : PrimrecPred (fun y => ∀ b : Bool, 0 < law c (y++[b])) := by
  have h (b : Bool) := (support c).comp (list_concat.comp Primrec.id (const b))
  exact ((h false).and (h true)).of_eq fun y => by simp [Bool.forall_bool]

private theorem dyadic {r : ℝ} (hr : 0 < r) : ∃ m : ℕ, 1/(2:ℝ)^m ≤ r := by
  have hv : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact ((hv.eventually_lt_const hr).mono fun _ h => h.le).exists

private theorem anti {i j : ℕ} (h : i ≤ j) : 1/(2:ℝ)^j ≤ 1/(2:ℝ)^i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem system_exists
    {s : S} (hc : Closed c s) (hs : Split c s) :
    ∃ t : S, Reach c s t ∧ ∃ a : ℝ, 0 < a ∧ ∀ x : Bool, ∃ w : Masked.System,
      w.ν = coin (fromState c t) ∧ w.x = x ∧ w.good = Both (law (fromState c t)) a := by
  obtain ⟨t,ht,u,D,B,r,hD,hr,hu,hb⟩ := bridge c s hc hs
  obtain ⟨m,hm⟩ := dyadic hr
  obtain ⟨L,hL,he,hmax⟩ := bounds c hc hs m
  have hpos : 0 < L := by omega
  let f := fromState c t
  let a := r * min (future c s (u++[false])) (future c s (u++[true]))
  have ha : 0 < a := mul_pos hr (lt_min (hu _) (hu _))
  have hab (b : Bool) : a ≤ r * future c s (u++[b]) := by
    apply mul_le_mul_of_nonneg_left _ hr.le; cases b <;> simp
  refine ⟨t,ht,a,ha,fun x => ?_⟩
  obtain ⟨q,hq,hqs⟩ := pattern (fromState c s) (u++[x]) (by rw [law_from]; exact hu _)
  let p (i : ℕ) := x :: q (span i-1)
  have hp : Primrec p := list_cons.comp (const _) (hq.comp (nat_sub.comp prim_span (const 1)))
  have length (i) : (p i).length = span i := by unfold p; rw [List.length_cons,(hqs _).1]; unfold span; omega
  have pos (i) : 0 < future c s (u++p i) := by
    simpa [law_from,p] using (hqs (span i-1)).2
  let G := B+u.length+1
  let E (i) := L*(span i+G)
  let F (i : ℕ) := i/L
  have hE : Primrec E := nat_mul.comp (const _) (nat_add.comp prim_span (const _))
  have hF : Primrec F := nat_div.comp .id (const _)
  have slack (i) : 1/(2:ℝ)^E i ≤ r * future c s (u++p i) := by
    have low := lower c he _ _ (pos i)
    refine le_trans ?_ (mul_le_mul hm low (by positivity) hr.le)
    rw [one_div_mul_one_div,← pow_add]; apply anti
    rw [List.length_append,length]; unfold E G
    simp only [Nat.mul_add,Nat.mul_one]; omega
  let cell (i : ℕ) (y : Word) := y++p i
  have comp : Primrec₂ cell := list_append.comp snd (hp.comp fst)
  have inside (i y) : y++[x] <+: cell i y := (List.prefix_append_right_inj y).mpr (List.prefix_append [x] _)
  let row (y) := ∀ b : Bool, 0 < law f (y++[b])
  have sib (y) (hy : row y) (_ : 0 < law f y) := hy (!x)
  refine ⟨{ μ := law f, src := source f, ν := coin f, prob := inferInstance, cylinder := cyl_mass f,
            support := support f, x := x, row := row, row_eff := row_eff f, cell := cell,
            cell_eff := comp, inside := inside, len := by simp [cell,length],
            ρ := fun i => 1/(2:ℝ)^F i, ρ_pos := fun i => by positivity,
            ρ_lt := fun i => div_le_self (by norm_num) (one_le_pow₀ (by norm_num)),
            ρ_low := (FiniteState.dyadic_margin hF).1, ρ_up := (FiniteState.dyadic_margin hF).2,
            ρ_bound := ⟨fun k => L*(2*k+5),nat_mul.comp (const _) (nat_add.comp (nat_mul.comp (const 2) .id) (const 5)),
              by intro k; simp only [F,Nat.mul_div_cancel_left _ hpos,le_refl]⟩,
            cell_mass := ?_,
            good := Both (law f) a, sibling := a, sib_pos := sib, sibling_pos := ha, sib_mass := fun _ h => h _,
            slack := fun i => 1/(2:ℝ)^E i, slack_pos := fun i => by positivity, slack_le := ?_,
            slack_low := (FiniteState.dyadic_margin hE).1, slack_up := (FiniteState.dyadic_margin hE).2,
            gap := G, base := L, base_pos := hpos, small := ?_, large := ?_, margin := fun _ => le_rfl,
            period := D, period_pos := hD, reserve := ?_ },rfl,rfl,rfl⟩
  · intro i y _; unfold f cell; rw [law_from,law_from]; apply hmax _ ht
    rw [length]; exact (Nat.mul_div_le i L).trans (by unfold span; omega)
  · intro i; apply anti; exact (Nat.div_le_self i L).trans ((show i ≤ span i+G by unfold span; omega).trans
      (Nat.le_mul_of_pos_left _ hpos))
  · intro y h; unfold f at h ⊢; rw [law_from] at h ⊢; exact lower c he _ y h
  · intro y d hy; unfold f; rw [law_from]; simpa using hmax t ht [] y d hy.ge
  · exact fun i n z hz hn => reserve c hr hu hb hab (p i) (slack i) n z hz hn

#print axioms system_exists
end UniversalPrior.Hidden
