import Pure.UniversalPrior.RawRace
namespace UniversalPrior.Atomless
open Finset Relation
open scoped Classical
variable {μ M : Word → ℝ} {P : Pick} {D : Rate} {L R : Race} (h : Rules μ M P D L R)
private theorem residual {c d e v w x y a : ℝ} (ep : 0 < e) (le : c ≤ 2) (hd : d = c - 2*e) (dn : 0 ≤ d) (cost : 0 < e * v) (gain : 8 * e * v < a) (bound : a+y ≤ x) (hx : x ≤ c*v) (keep : (1-2*e)*v < w) : y ≤ d*w := by
  have lim := mul_le_mul_of_nonneg_right (show d ≤ 2 by linarith) cost.le
  linarith only [hx, bound, cost, lim, gain, congrArg (· * v) hd, mul_le_mul_of_nonneg_left keep.le dn]

include h in
theorem divert {i v p} (hv : Live μ M P D L R i v) (hp : P (2*i) v.1 p) (hr : R (i,v,p)) :
    ∃ z, Live μ M P D L R i z ∧ z.2.2 < v.2.2 := by
  obtain ⟨hs,hx,hn⟩ := live_pos h hv
  have g := h.good _ _ _ hp
  obtain ⟨q,hq,_⟩ := h.rate (2*i) _ _ _ hx g.other hs
  let z : Node := (p.1++[!p.2.1],q,v.2.2-1)
  have edge : Edge P D L R i v z := ⟨p,hp,.inr (.inr ⟨hr,hq,rfl,rfl⟩)⟩
  have he := e_pos (2*i)
  have hc : cap i z.2.2 = cap i v.2.2 - 2*e (2*i) := by
    simp only [z,cap,Nat.cast_sub hn,Nat.cast_one]; ring
  have hc' : 0 ≤ cap i z.2.2 := by unfold cap; positivity
  have hle := hv.2.1
  have hdec : cap i z.2.2 ≤ 2 := hc.le.trans ((sub_le_self _ (mul_nonneg (by norm_num) he.le)).trans hle)
  refine ⟨z,⟨hv.1.tail edge,hdec,?_⟩,Nat.sub_lt hn Nat.one_pos⟩
  have bound : M (p.1 ++ [p.2.1]) + M z.1 ≤ M v.1 := by
    refine le_trans ?_ (semi_below h.uni.1 g.ext)
    simp only [z]; cases p.2.1 <;> simp only [Bool.not_true,Bool.not_false] <;>
      linarith only [h.uni.1.step p.1]
  have hh : μ v.1 / 2 < μ p.1 := by
    linarith only [hx,g.high,mul_le_mul_of_nonneg_right (e_le (2*i)) hx.le]
  have pay : 16 * e (2*i) * val v.2.1 * μ p.1 < M (p.1 ++ [p.2.1]) := (h.race (i,v,p)).2.1 hr
  have keep : (1-2*e (2*i)) * stake μ v < stake μ z := (h.fits (2*i) v.1 (p.1++[!p.2.1]) v.2.1 q hq).1
  have pos := mul_pos hs hx
  have cost : 0 < e (2*i) * stake μ v := mul_pos he pos

  have gain : 8 * e (2*i) * stake μ v < M (p.1 ++ [p.2.1]) := by
    unfold stake
    linarith only [pay,mul_lt_mul_of_pos_left hh (show 0 < 16 * e (2*i) * val v.2.1 by positivity)]
  exact residual he hle hc hc' cost gain bound hv.2.2 keep

/- At the smallest live counter the payment side cannot win. If the high
certificate wins, some late cell must be affordable by prefix-free accounting. -/
include h in
theorem ordinary {i v p} (hv : Live μ M P D L R i v) (hp : P (2*i) v.1 p)
    (hl : L (i,v,p)) : ∃ u ∈ p.2.2.2, Live μ M P D L R i (u,v.2) := by
  have g := h.good _ _ _ hp
  let F := (p.2.2.1 :: p.2.2.2).toFinset
  have hF : F.Nonempty := ⟨p.2.2.1,by simp [F]⟩
  have bound : ∑ u ∈ F, M u ≤ M v.1 := by
    refine le_trans (le_of_eq (sum_congr (show F = F from rfl) fun u hu => ?_))
      (antichain_below h.uni.1.nonneg h.uni.1.step g.free.anti v.1)
    exact (if_pos (g.down u (List.mem_toFinset.mp hu)).1).symm
  have total : ∑ u ∈ F, μ u = μ v.1 := (List.sum_toFinset μ g.free.nodup).trans g.total
  by_contra! bad
  have over (u) (hu : u ∈ F) : cap i v.2.2 * (val v.2.1 * μ u) < M u := by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hu) with rfl | hu
    · exact (h.race (i,v,p)).1 hl
    · have he : Edge P D L R i v (u,v.2) := ⟨p,hp,.inr (.inl ⟨hl,hu,rfl⟩)⟩
      exact lt_of_not_ge fun hle => bad u hu ⟨hv.1.tail he,hv.2.1,hle⟩
  have hlt := sum_lt_sum_of_nonempty hF over
  rw [← mul_sum,← mul_sum,total] at hlt
  exact hlt.not_ge (bound.trans hv.2.2)

def Stable (μ M : Word → ℝ) (P : Pick) (D : Rate) (L R : Race) (i : ℕ) (s : ℝ) (x : Word) :=
  ∃ v, Live μ M P D L R i v ∧ val v.2.1 = s ∧ v.1 = x ∧
    ∀ z, Live μ M P D L R i z → v.2.2 ≤ z.2.2

include h in
theorem first (i) : ∃ s x, 0 < s ∧ Stable μ M P D L R i s x := by
  have hex : ∃ n, ∃ v, Live μ M P D L R i v ∧ v.2.2 = n := ⟨_,_,live_root h i,rfl⟩
  obtain ⟨v,hv,hvn⟩ := Nat.find_spec hex
  exact ⟨_,_,(live_pos h hv).1,v,hv,rfl,rfl,fun z hz => hvn.le.trans (Nat.find_min' hex ⟨z,hz,rfl⟩)⟩

include h in
theorem advance {V : ℕ → Word → ℝ} (funded : ∀ i v, ReflTransGen (Edge P D L R i)
    (rootNode i) v → ∀ y, Mark μ P i v y ≤ V i y) (i s x) (hx : Stable μ M P D L R i s x) :
    M x ≤ 2*s*μ x ∧ ∃ p u, P (2*i) x p ∧ u ∈ p.2.2.1 :: p.2.2.2 ∧ Stable μ M P D L R i s u ∧
      (u = p.2.2.1 → M (p.1 ++ [p.2.1]) ≤ 16 * e (2*i) * s * μ p.1 ∧ s*μ p.1 ≤ V i p.1) := by
  obtain ⟨v,hv,rfl,rfl,hmin⟩ := hx
  obtain ⟨hs,hx,_⟩ := live_pos h hv
  refine ⟨hv.2.2.trans ?_,?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hv.2.1 (mul_pos hs hx).le
  obtain ⟨p,hp,_⟩ := h.pick (2*i) _ hx
  have nr : ¬ R (i,v,p) := by
    intro hr
    obtain ⟨z,hz,hlt⟩ := divert h hv hp hr
    exact hlt.not_ge (hmin _ hz)
  have same (u) (hu : Live μ M P D L R i (u,v.2)) : Stable μ M P D L R i (val v.2.1) u :=
    ⟨_,hu,rfl,rfl,hmin⟩
  by_cases hl : L (i,v,p)
  · obtain ⟨u,hu,hlive⟩ := ordinary h hv hp hl
    refine ⟨p,u,hp,List.mem_cons_of_mem _ hu,same u hlive,?_⟩
    rintro rfl
    exact ((List.nodup_cons.mp (h.good _ _ _ hp).free.nodup).1 hu).elim
  have neither := mt (h.race (i,v,p)).2.2.1 (not_or.mpr ⟨hl,nr⟩)
  have edge : Edge P D L R i v (p.2.2.1,v.2) := ⟨p,hp,.inl rfl⟩
  have hv' : Live μ M P D L R i (p.2.2.1,v.2) := ⟨hv.1.tail edge,hv.2.1,
    le_of_not_gt (not_or.mp neither).1⟩
  refine ⟨p,_,hp,List.mem_cons_self,same _ hv',fun _ => ⟨le_of_not_gt (not_or.mp neither).2,?_⟩⟩
  have hm := funded i v hv.1 p.1
  unfold Mark at hm
  rwa [if_pos (show ∃ q, P (2*i) v.1 q ∧ q.1 = p.1 from ⟨p,hp,rfl⟩)] at hm

end UniversalPrior.Atomless
