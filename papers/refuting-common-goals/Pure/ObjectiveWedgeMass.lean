import Pure.ObjectiveMoving

/-! A moving-scale limit converts strict face growth to two uniform mass caps.
Below the leak scale the point cap gains an extra exponential factor. -/
namespace ObjectiveTransport.Triple.CPZProof
open Filter Real
noncomputable section

theorem Models.mass_cap {F : Net 2} {d x y a b γ η : ℝ} {f : Profile}
    (m : Models F d f) (l : Large F d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ax : a ≤ x) (by' : b ≤ y) (h : x+y < 1) (hg : 0 < γ) (he : 0 < η) (_le : η ≤ 1-x-y)
    (growth : ∀ u v, a ≤ u → b ≤ v → u+v ≤ 1 → (2+γ)*(u+v-a-b) ≤ face f u v - face f a b) :
    ∀ᶠ i in along F, ∀ r, rad i.R (1-x-y) ≤ r → r ≤ 1 →
      (MP i.S (rad i.R x) (rad i.R y) r ≤ (i.m a b (a+b) * rad i.R (2*(x+y-a-b)-γ*η/8))*r^2) ∧
      (ML i.S (rad i.R x) (rad i.R y) r ≤ (i.m a b (a+b) * rad i.R (2*(x+y-a-b)-γ*η/8))*r^2) ∧
      (r ≤ rad i.R η → MP i.S (rad i.R x) (rad i.R y) r ≤
        (i.m a b (a+b) * rad i.R (2*(x+y-a-b)+γ*η/2))*r^2) := by
  classical
  by_contra bad
  have ex := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp bad)
  simp only [not_forall, exists_prop] at ex
  obtain ⟨r,e⟩ := eventually_choose ex
  obtain ⟨s,hs,sl,t⟩ := tested_rate (x:=x) (y:=y) (b:=r) (e.mono fun _ q => ⟨q.1,q.2.1⟩)
  obtain ⟨p,q⟩ := m.pair l t (ha.trans ax) (hb.trans by') hs (by linarith)
  have base : Rate F (fun i => i.m a b (a+b)) (d-face f a b) :=
    m _ _ _ (by unfold D; split_ands <;> linarith)
  have cap (z : ℝ) := (base.mul (rate_rad F (2*(x+y-a-b)+z))).mul (t.pow 2)
  have weak := cap (-(γ*η/8)); simp only [← sub_eq_add_neg,Nat.cast_ofNat] at weak
  have gp := growth (x+s) y (by linarith) by' (by linarith)
  have gq := growth x (y+s) ax (by linarith) (by linarith)
  have pay := mul_nonneg hg.le (show 0 ≤ x+y-a-b by linarith)
  have positive := mul_pos hg he
  have slack := mul_nonneg hg.le hs
  have pp := p.eventually_lt weak (by linarith only [positive,gp,pay,slack])
  have qq := q.eventually_lt weak (by linarith only [positive,gq,pay,slack])
  have fail := ((e.and pp).and qq).mono (fun _ z => by
    have h := z.1.1.2.2
    exact Classical.not_imp.mp (fun good => h ⟨z.1.2.le,z.2.le,good⟩))
  have large := t.le (rate_rad F η) (fail.mono fun _ z => z.1)
  have strong := cap (γ*η/2); norm_num only [Nat.cast_ofNat] at strong
  have use_gain := mul_le_mul_of_nonneg_left (show η ≤ s by linarith) hg.le
  have sharp := p.eventually_lt strong (by linarith only [positive,gp,pay,use_gain])
  obtain ⟨_,z,k⟩ := (fail.and sharp).exists
  exact z.2 k.le

#print axioms Models.mass_cap
end
end ObjectiveTransport.Triple.CPZProof
