import Pure.UniversalPrior.Avoidance
import Pure.UniversalPrior.Reach

/-! From a permanent search graph to a random history of raw undershoots.
The mixture is fixed before choosing a graph index. Permanence supplies
cofinal bounds, while the effective avoidance test selects early cells. -/
namespace UniversalPrior.Atomless
open Primrec Finset
variable {μ M : Word → ℝ}

theorem select_scale (hu : Universal M) (V : ℕ → Word → ℝ)
    (hl : Lower (fun z : ℕ × Word => V z.1 z.2)) (hs : ∀ i, Semimeasure (V i))
    {t : ℝ} (ht : 0 < t) :
    ∃ (i : ℕ) (a : ℝ), e (2*i) < t ∧ 0 < a ∧ 16 * e (2*i) < t * a ∧ ∀ x, a * V i x ≤ M x := by
  obtain ⟨U,hsu,hlu,hv⟩ := geometric_mix V hl hs
  obtain ⟨c,hc,hd⟩ := (universal_iff.mp hu).2.2 U hsu hlu
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (max (1/t) (1/(t*c))) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨hi₁,hi₂⟩ := max_lt_iff.mp hi
  refine ⟨i,c * (1 / (2:ℝ)^(i+1)),?_,by positivity,?_,fun x => ?_⟩
  · rw [e,div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀' ht).mp hi₁).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) ht.le)
  · rw [e,show 2*i+5 = i+(i+1)+4 by omega,pow_add _ (i+(i+1)) 4,pow_add _ i (i+1)]
    field_simp
    linarith [(div_lt_iff₀ (mul_pos ht hc)).mp hi₂]
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hv i x) hc.le).trans (hd x)

private theorem prefix_eq {α : ℕ → Bool} {x : Word} {n : ℕ} (hx : x <+: pref α n) :
    pref α x.length = x := by
  have h : x.length ≤ n := by simpa [pref] using hx.length_le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hy : pref α x.length <+: pref α (x.length+d) := by
    unfold pref; rw [List.ofFn_add]; exact List.prefix_append _ _
  exact (List.prefix_of_prefix_length_le hy hx (by simp [pref])).eq_of_length_le (by simp [pref])

private theorem cofinal_tests (hμ : Source μ) (hu : Universal M) {α : ℕ → Bool} {s : ℝ}
    (h : ∀ N, ∃ n ≥ N, M (pref α n) ≤ 2*s*μ (pref α n)) : MuTests μ α := by
  have hp (n) : 0 < μ (pref α n) := by
    obtain ⟨m,hm,hb⟩ := h n
    have hpos : 0 < μ (pref α m) := lt_of_le_of_ne (hμ.nonneg _) fun he => by
      rw [← he,mul_zero] at hb; exact (hu.pos _).not_ge hb
    have ha : Antitone (fun k => μ (pref α k)) := by
      apply antitone_nat_of_succ_le
      intro k
      rw [pref_succ,← hμ.step (pref α k)]
      cases α k
      · exact le_add_of_nonneg_right (hμ.nonneg _)
      · exact le_add_of_nonneg_left (hμ.nonneg _)
    exact hpos.trans_le (ha hm)
  apply tests_of_cofinal hμ hp
  intro S hs hl
  obtain ⟨c,hc,hd⟩ := (universal_iff.mp hu).2.2 S hs hl
  refine ⟨2*s/c,fun N => ?_⟩
  obtain ⟨n,hn,hb⟩ := h N
  exact ⟨n,hn,by rw [div_mul_eq_mul_div,le_div_iff₀' hc]; exact (hd _).trans hb⟩

section Graph
variable (hμ : Source μ) (hu : Universal M) {Picks : ℕ → Word → Plan → Prop}
    (hre : REPred (fun z : ℕ × Word × Plan => Picks z.1 z.2.1 z.2.2))
    (hp : ∀ j x, 0 < μ x → ∃! p, Picks j x p) (hg : ∀ j x p, Picks j x p → Good μ j x p)
    (V : ℕ → Word → ℝ) (hl : Lower (fun z : ℕ × Word => V z.1 z.2)) (hs : ∀ i, Semimeasure (V i))
    (P : ℕ → ℝ → Word → Prop) (start : ∀ i, ∃ (s : ℝ) (x : Word), 0 < s ∧ P i s x)
    (next : ∀ i s x, P i s x → M x ≤ 2*s*μ x ∧ ∃ p u, Picks (2*i) x p ∧
      u ∈ p.2.2.1 :: p.2.2.2 ∧ P i s u ∧ (u = p.2.2.1 →
      M (p.1 ++ [p.2.1]) ≤ 16 * e (2*i) * s * μ p.1 ∧ s*μ p.1 ≤ V i p.1))
include hμ hu hre hp hg hl hs start next

/-- The selected graph produces arbitrarily small raw forecasts on bits
whose true conditional probability is close to or above one half. -/
theorem raw_of_graph_small {t : ℝ} (htpos : 0 < t) :
    ∃ α, MuRandom μ α ∧ ∀ N, ∃ n ≥ N, raw M α n < t ∧ 1/2-t < raw μ α n := by
  obtain ⟨i,a,he,hap,ha,hdom⟩ := select_scale hu V hl hs htpos
  obtain ⟨s,x,hsp,hx⟩ := start i
  let T := Subtype (P i s)
  choose p u pick member perm early using fun z : T => (next i s z.val z.property).2
  let jump := fun z : T => (⟨u z,perm z⟩ : T)
  let z := fun n : ℕ => jump^[n] ⟨x,hx⟩
  let y := fun n => (z n).val
  have step (n) : y (n+1) = u (z n) := by
    exact congrArg Subtype.val (Function.iterate_succ_apply' jump n (⟨x,hx⟩ : T))
  have down (n) : y n <+: y (n+1) ∧ (y n).length < (y (n+1)).length := by
    rw [step]; exact (hg _ _ _ (pick (z n))).down _ (member (z n))
  have len (n) : n ≤ (y n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (down n).2)
  obtain ⟨α,hα⟩ := history_of_chain y (fun n => (down n).1) len
  have ht : MuTests μ α := cofinal_tests (s := s) hμ hu fun n =>
    ⟨_,len n,by rw [hα]; exact (next i s _ (z n).property).1⟩
  have hr := ht.random hμ
  refine ⟨α,hr,fun N => ?_⟩
  obtain ⟨n,hn,hcell⟩ := early_often hμ ht hre hp hg (2*i) (fun k => (y k).length)
    (fun k => p (z k)) (fun k => by rw [hα]; exact pick (z k))
    (fun k => by rw [hα,step]; exact member (z k)) N
  rw [hα,step] at hcell
  obtain ⟨hm,hv⟩ := early (z n) hcell
  have g := hg _ _ _ (pick (z n))
  let l := (p (z n)).1.length
  have hpref : (p (z n)).1 ++ [(p (z n)).2.1] <+: pref α (y (n+1)).length := by
    rw [hα,step,hcell]; exact g.early
  have hpre := prefix_eq ((List.prefix_append _ _).trans hpref)
  have hpost := prefix_eq hpref
  rw [List.length_append,List.length_singleton] at hpost
  refine ⟨l,hn.trans ((len n).trans g.ext.length_le),?_⟩
  have hy : 0 < μ (p (z n)).1 := by rw [← hpre]; exact hr.support _
  have hlow : 1/2-e (2*i) < raw μ α l := by
    unfold l raw; rw [hpost,hpre,lt_div_iff₀ hy]; exact g.nearHalf
  have hhi : raw M α l < t := by
    unfold l raw; rw [hpost,hpre,div_lt_iff₀ (hu.pos _)]
    have gain := (mul_le_mul_of_nonneg_left hv hap.le).trans (hdom _)
    linarith only [mul_le_mul_of_nonneg_left gain htpos.le,hm,mul_lt_mul_of_pos_right ha (mul_pos hsp hy)]
  exact ⟨hhi,by linarith only [he,hlow]⟩

theorem raw_of_graph_lt_half {δ : ℝ} (hd : δ < 1/2) :
    ∃ α, MuRandom μ α ∧ ∀ N, ∃ n ≥ N, raw M α n + δ < raw μ α n := by
  obtain ⟨α,hr,h⟩ := raw_of_graph_small hμ hu hre hp hg V hl hs P start next
    (show (0:ℝ) < (1/2-δ)/2 by linarith)
  refine ⟨α,hr,fun N => ?_⟩
  obtain ⟨n,hn,h₁,h₂⟩ := h N
  exact ⟨n,hn,by linarith only [h₁,h₂]⟩

theorem raw_of_graph :
    ∃ α, MuRandom μ α ∧ ∀ N, ∃ n ≥ N, raw M α n + 1/6 < raw μ α n :=
  raw_of_graph_lt_half hμ hu hre hp hg V hl hs P start next (by norm_num)

end Graph
#print axioms raw_of_graph_lt_half
#print axioms raw_of_graph
end UniversalPrior.Atomless
