import Pure.ObjectiveWedgeTransfer
import Pure.ObjectiveWedgeMass
import Pure.ObjectiveWedgeMin

/-! The same exponent survives a tilted hole: an exceptional contact
must lie in a thin strip, which strictly reduces the total terminal count. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Filter Real Topology
noncomputable section

theorem no_wedge (term : TerminalBound) {d : ℝ} (hd : 2 < d) (w : WideWedge d) : False := by
  obtain ⟨U,l,W⟩ := w.extract (by linarith)
  obtain ⟨f,m⟩ := l.models
  obtain ⟨a,b,γ,ha,hb,ab,hg,gap,growth,eff⟩ := wedge_min (m.branch l) hd (wedge_edge m l W)
  obtain ⟨η,he,limit,big⟩ := separated_scale m l W ha hb ab gap
  obtain ⟨x,y,t,ax,by',ht,h,near,e⟩ := eff (min η (γ*η/32)) (by positivity)
  have hx := ha.trans ax; have hy := hb.trans by'
  have s : x+y+t < a+b+η := near.trans_le (by gcongr; exact min_le_left ..)
  have dt : η < 1-x-y := by linarith
  have near' : x+y+t < a+b+γ*η/32 := near.trans_le (by gcongr; exact min_le_right ..)
  obtain ⟨C,k,hc,est⟩ := estimate term
  have caps := m.mass_cap l ha hb ax by' (by linarith) hg he dt.le growth
  have fee' := terminal_loss m l ha hb ax by' ht h near' hc k
  have wide := ((l.const (by norm_num : (0:ℝ)<32)).mul (rate_rad U (1-x-y))).eventually_lt
    (rate_rad U η) (by linarith)
  have enough := (l.const (by norm_num : (0:ℝ)<2)).eventually_lt (rate_rad U (-η)) (by linarith)
  apply m.obstruct l hx hy ht h (by simpa using e)
  obtain ⟨D₀,k₀,h₀,T⟩ := transfer_or_contacts (dim := 2)
  have ok : ∀ᶠ i in along U, ∃ b z, Tested D₀ k₀ x y t i b z := by
    filter_upwards [big,wide,enough,caps,fee',l.rich (x+t) y (x+y+t) (by unfold D; split_ands <;> linarith),
      l.rich x (y+t) (x+y+t) (by unfold D; split_ands <;> linarith)] with i large wid en cap loss p q
    have c : rad i.R (1-x-y) * (rad i.R x * rad i.R y) = rad i.R 1 := by
      rw [← rad_add,← rad_add]; congr 1; ring
    have eq : rad i.R (x+y+t) = rad i.R t * (rad i.R x*rad i.R y) := by
      rw [rad_add,rad_add,mul_comm]
    unfold Sample.rich at p q
    rw [eq,rad_add,mul_comm (rad i.R x) (rad i.R t)] at p
    rw [eq,rad_add,mul_comm (rad i.R y) (rad i.R t)] at q
    have u := rad_pos i.R x; have v := rad_pos i.R y
    have dr := rad_pos i.R (1-x-y); have lr := rad_pos i.R η
    have lq : rad i.R η ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) i.pos.le)
    have lt : rad i.R t ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) i.pos.le)
    rcases T i.S _ _ _ _ _ i.ne u v dr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) i.pos))
      lt i.one p q with ⟨o,raw⟩|yes
    · obtain ⟨H,wh,hu⟩ := large
      have stripe : 2 ≤ rad i.R x * H * rad i.R η := by
        have a' : rad i.R x = rad i.R (x-a) * rad i.R a := by rw [← rad_add,sub_add_cancel]
        rw [a',mul_assoc _ (rad i.R a)]
        apply en.le.trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.le (rad_pos i.R (x-a)).le) lr.le)
        unfold rad; rw [← exp_add,← exp_add]; apply exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_right (show x-a ≤ η by linarith) i.pos.le]
      let P := coarse i a b x y (γ*η/2)
      let L := coarse i a b x y (-(γ*η/8))
      have base : 0 ≤ i.m a b (a+b) := mass_nonneg ..
      have np : 0 ≤ P := mul_nonneg base (rad_pos ..).le
      have pl : P ≤ L := mul_le_mul_of_nonneg_left (rad_mono i.pos (by linarith [mul_pos hg he])) base
      have maxL : mass i.S (rad i.R x) (rad i.R x * rad i.R y) (rad i.R y) ≤ L := by
        have j := (cap 1 ((rad_mono i.pos dt.le).trans lq) le_rfl).2.1
        simpa only [ML,one_pow,one_mul,mul_one,L,coarse,sub_eq_add_neg] using j
      rw [← c] at wh
      have bd := est wh u v dr wid lq stripe np pl maxL
        (fun r lo hi => (cap r lo (hi.trans lq)).2.2 hi)
        (fun r lo hi => by simpa only [L,coarse,sub_eq_add_neg] using (cap r lo hi).2.1) o
      exact False.elim (loss.not_ge (paid i.ne u v (rad_pos ..) dr lt raw bd))
    · exact yes
  obtain ⟨u,hu⟩ := eventually_choose (p := fun i q => Tested D₀ k₀ x y t i q.1 q.2)
    (α := ℝ × ℝ) (ok.mono fun _ ⟨a,b,h⟩ => ⟨(a,b),h⟩)
  exact ⟨D₀,k₀,fun i => (u i).1,fun i => (u i).2,h₀,hu⟩

#print axioms no_wedge
end
end ObjectiveTransport.Triple.CPZProof.Slice
