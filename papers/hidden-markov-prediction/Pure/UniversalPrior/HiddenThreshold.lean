import Pure.UniversalPrior.HiddenDecision
import Pure.UniversalPrior.HiddenOccupancy
import Pure.UniversalPrior.HiddenDiffuseSharp

/-! Thresholds for the diffuse mass. A diagram with the correct sink count
certifies a subset of the final splitting states. Numerical tests always
use the input probabilities, never the diagram representative's values. -/
namespace UniversalPrior.Hidden
open Primrec Atomless Weak Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : ℕ → Chain S)
  (hi : Lower (fun z : ℕ × S => (c z.1).initial z.2))
  (he : Lower (fun z : ℕ × S × Bool × S => (c z.1).step z.2.1 z.2.2.1 z.2.2.2))

private noncomputable def targets (d : Chain S) := univ.filter (fun s => Closed d s ∧ Split d s)
private def test (q : ℝ) (u d : Chain S) :=
  ∃ n, q < ∑ x ∈ (layerWords n).toFinset, ∑ t ∈ targets d, flow u x t

private theorem test_mono {q : ℝ} {u d : Chain S} (e : sinks d = sinks u)
    (h : ∀ s b t, 0 < d.step s b t → 0 < u.step s b t) (a : test q u d) : q < diffuse u := by
  have sub : targets d ⊆ targets u := by
    simp only [targets,subset_iff,mem_filter,mem_univ,true_and]
    exact fun _ h' => ⟨closed_of_equal d u h e h'.1,mono_split d u h h'.2⟩
  obtain ⟨n,hn⟩ := a
  exact (diffuse_gt_iff u q).mpr ⟨n,hn.trans_le (sum_le_sum fun x _ =>
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => flow_nonneg _ _ _)⟩

private noncomputable def score (q : ℝ) (u : Chain S) :=
  2 * (Fintype.card S - sinks u) + if q < diffuse u then 1 else 0

include hi he
private theorem score_re (q : Q) : REPred (fun z : ℕ × ℕ => z.2 < score (val q) (c z.1)) := by
  obtain ⟨F,hF⟩ := reps c
  let k := fun d : Chain S => 2 * (Fintype.card S - sinks d)
  let P := fun (z : ℕ × ℕ) (d : F) => (∀ i, diagram d.val i → diagram (c z.1) i) ∧
    (z.2 < k d.val ∨ (z.2 = k d.val ∧ test (val q) (c z.1) d.val))
  have re : REPred (fun z => ∃ d, P z d) := by
    apply someOf; intro d
    have h := (occupancy_lower c hi he (targets d.val)).cut
    have r := re_pull (Y := ℕ × ℕ) h (Primrec.id.pair (const (q,(0,0))))
    have rt : REPred (fun x => test (val q) (c x) d.val) := by
      simpa only [id_eq,show val (0,0) = 0 by simp [val],sub_zero,test] using re_ex r
    have rp := re_pull (Y := ℕ × ℕ) rt fst
    exact re_and (subdiagrams c hi he _)
      (re_or (re_prim (nat_lt.comp snd (const _))) (re_and (re_prim (Primrec.eq.comp snd (const _))) rp))
  refine re.of_eq fun z => ?_
  constructor
  · rintro ⟨d,h,lo⟩
    have step := fun s b t => h (.inr (s,b,t))
    have le := sinks_anti d.val (c z.1) step
    have bd := (sinks_bounds d.val).2
    unfold k at lo; unfold score
    rcases lo with l|⟨l,hh⟩
    · omega
    by_cases e : sinks d.val = sinks (c z.1)
    · rw [if_pos (test_mono e step hh)]; omega
    · omega
  · intro lt; obtain ⟨d,hd,e⟩ := hF z.1
    have step (s b t) := iff_of_eq (congrFun e (.inr (s,b,t)))
    have eq := le_antisymm (sinks_anti (c z.1) d (fun s b t => (step s b t).mpr))
      (sinks_anti d (c z.1) (fun s b t => (step s b t).mp))
    refine ⟨⟨d,hd⟩,fun i => (iff_of_eq (congrFun e i)).mp,?_⟩
    change z.2 < k d ∨ z.2 = k d ∧ test (val q) (c z.1) d
    unfold k; rw [eq]; unfold score at lt
    split at lt
    · rename_i gt
      refine or_iff_not_imp_left.mpr fun hn => ⟨by omega,?_⟩
      obtain ⟨n,h⟩ := (diffuse_gt_iff _ _).mp gt
      have sub : targets (c z.1) ⊆ targets d := by
        intro t ht; obtain ⟨_,cl,sp⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_univ _,closed_of_equal _ _ (fun s b t => (step s b t).mpr) eq.symm cl,
          mono_split _ _ (fun s b t => (step s b t).mpr) sp⟩
      exact ⟨n,h.trans_le (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => flow_nonneg _ _ _)⟩
    · exact .inl (by omega)

theorem diffuse_interval (q : Q) {a b : ℕ} (h : ∀ x, a ≤ sinks (c x) ∧ sinks (c x) ≤ b) :
    Level (2 * (b-a) + 1) (fun x => val q < diffuse (c x)) := rank_interval c (fun x => val q < diffuse (c x)) (score_re c hi he q) h

theorem diffuse_level (q : Q) : Level (2 * Fintype.card S - 1) (fun x => val q < diffuse (c x)) :=
  rank_full c _ (score_re c hi he q)

theorem diffuse_re (q : Q) {k : ℕ} (h : ∀ x, sinks (c x) = k) : REPred (fun x => val q < diffuse (c x)) := by
  refine (re_pull (score_re c hi he q) (Primrec.id.pair (const (2 * (Fintype.card S - k))))).of_eq ?_
  intro x; simp only [id_eq,score,h]; split <;> simp [*]

#print axioms diffuse_interval
#print axioms diffuse_level
#print axioms diffuse_re
end UniversalPrior.Hidden
