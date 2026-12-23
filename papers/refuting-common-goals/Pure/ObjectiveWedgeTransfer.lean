import Pure.ObjectiveObstruction
import Pure.ObjectiveWedgeEdge
import Pure.ObjectiveWedgeTerminal

/-! A tilted minimizer gives a power strip after rescaling. At nearby
base points, a cascade with no drop would see this strip at the terminal
scale. Its total incidence bound then pays a fixed positive exponent. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Filter Real Topology Finset
noncomputable section

variable {U : Net 2} {d a b x y t γ η : ℝ} {f : Profile}

def HasWedge (S : Finset F) (δ _ : ℝ) := ∃ h, 0 < h ∧ Wedge S δ h

theorem WideWedge.extract (w : WideWedge d) (hd : 0 < d) :
    ∃ U : Net 2, Large U d ∧ ∀ᶠ i in along U, ∃ h, 0 < h ∧ Wedge i.S (rad i.R 1) h := by
  have supply : Supply HasWedge d := by
    intro A ε he
    obtain ⟨S,ne,unit,g,prop⟩ := w (max A 0)
    have nn := (le_max_right ..).trans g
    exact ⟨S,ne,unit,(le_max_left ..).trans g,1,le_rfl,by rw [log_one]; positivity,prop⟩
  apply supply.large _ hd
  rintro S T δ C H ⟨h,ph,g,G,prop⟩ _ sub _ _
  refine ⟨h,ph,g,G,?_⟩
  intro p hp
  obtain ⟨m,l,u,q⟩ := prop p (sub hp)
  exact ⟨m,l,u,fun z hz => q z (sub hz)⟩

theorem wedge_edge (m : Models U d f) (l : Large U d)
    (w : ∀ᶠ i in along U, ∃ h, 0 < h ∧ Wedge i.S (rad i.R 1) h) :
    ∀ x y, 0 ≤ x → 0 ≤ y → x+y=1 → d ≤ face f x y := by
  obtain ⟨C,one,cap⟩ := Wedge.edge
  intro x y hx hy eq
  suffices d - face f x y ≤ 0 by linarith
  apply (m x y (x+y) (by unfold D; split_ands <;> linarith)).le (l.const (zero_lt_one.trans_le one))
  filter_upwards [w] with i hi
  obtain ⟨h,_,W⟩ := hi
  have t : rad i.R x * rad i.R y = rad i.R 1 := by rw [← rad_add,eq]
  unfold Sample.m; rw [rad_add]
  obtain ⟨o,e⟩ := attained i.S (rad i.R x) (rad i.R x*rad i.R y) (rad i.R y)
  rw [e]; exact cap _ _ _ W _ _ (rad_pos ..) (rad_pos ..) t o

theorem separated_scale (m : Models U d f) (l : Large U d)
    (w : ∀ᶠ i in along U, ∃ h, 0 < h ∧ Wedge i.S (rad i.R 1) h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b < 1) (gap : 2*(1-a-b) < d-face f a b) :
    ∃ η, 0 < η ∧ 2*η < 1-a-b ∧ ∀ᶠ i in along U,
      ∃ h, Wedge i.S (rad i.R 1) h ∧ exp (3*η*i.R) < rad i.R a*h := by
  let r := 1-a-b
  have pr : 0 < r := by unfold r; linarith
  obtain ⟨D,hD,g⟩ := exists_between ((lt_div_iff₀ pr).mpr gap : 2 < (d-face f a b)/r)
  obtain ⟨q,A,hq,force⟩ := Wedge.force hD
  let η := min (r/4) (q*r/4)
  have pe : 0 < η := by unfold η; positivity
  have cut : 3*η ≤ q*r := by linarith [show η ≤ q*r/4 from min_le_right ..]
  have cap : 2*η < r := by linarith [show η ≤ r/4 from min_le_left ..]
  have size := (m a b (a+b) (by unfold CPZProof.D; split_ands <;> linarith)).lim.eventually
    (lt_mem_nhds ((lt_div_iff₀ pr).mp g))
  refine ⟨η,pe,cap,?_⟩
  filter_upwards [w,l.grows.eventually (eventually_ge_atTop (A/r)),size] with i hi big large
  obtain ⟨h,hh,W⟩ := hi
  have eq : rad (r*i.R) 1 * (rad i.R a * rad i.R b) = rad i.R 1 := by
    unfold rad r; rw [← exp_add,← exp_add]; congr 1; ring
  have sz : exp (D*(r*i.R)) ≤ mass i.S (rad i.R a) (rad i.R a*rad i.R b) (rad i.R b) := by
    rw [← rad_add]; apply (le_log_iff_exp_le (mass_pos i.ne (rad_valid i.pos le_rfl))).mp
    unfold Sample.m at large; linarith only [(lt_div_iff₀ i.pos).mp large]
  refine ⟨h,W,lt_of_le_of_lt (exp_le_exp.mpr (show 3*η*i.R ≤ q*(r*i.R) by
    linarith only [mul_le_mul_of_nonneg_right cut i.pos.le])) ?_⟩
  exact force i.S _ _ _ _ (by linarith [(div_le_iff₀ pr).mp big]) (rad_pos ..) (rad_pos ..) hh (eq.symm ▸ W) sz

def coarse (i : Sample 2) (a b x y s : ℝ) := i.m a b (a+b) * rad i.R (2*(x+y-a-b)+s)

def fee (C : ℝ) (k : ℕ) (e : ℝ) := 16*(30^5*4^5)^2*(C*(1+|log e|)^k)

theorem paid {S : Finset F} {H C u w r e P L : ℝ} {k : ℕ} {o : F}
    (ne : S.Nonempty) (hu : 0 < u) (hw : 0 < w) (hr : 0 < r) (he : 0 < e) (lr : r ≤ 1)
    (raw : mass S u (u*w) w * MP S u w r * ML S u w r * e ≤
      (30^5*4^5)*H^2*MJ S u w r*r*(4*terminalBox S u w e o))
    (term : (terminalBox S u w e o)^2 ≤ C*(1+|log e|)^k*e^2*(mass S u (u*w) w)^2*P*L) :
    (ML S u w r)^2 ≤ fee C k e*H^4*P*L := by
  let M := mass S u (u*w) w
  have pm : 0 < M := mass_pos ne ⟨hu,by positivity,hw,le_rfl⟩
  have pp : 0 < MP S u w r := mass_pos ne (radius_p hu hw hr)
  have ml : 0 ≤ ML S u w r := mass_nonneg ..
  have jm : MJ S u w r*r ≤ MP S u w r :=
    (mul_le_of_le_one_right (mass_nonneg ..) lr).trans
      (mass_mono _ le_rfl le_rfl (mul_le_of_le_one_left hw.le lr))
  have nb : 0 ≤ terminalBox S u w e o := contacts_nonneg
  have bd : M*ML S u w r*e ≤ 30^5*4^5*H^2*(4*terminalBox S u w e o) := by
    apply le_of_mul_le_mul_left _ pp
    have c := mul_le_mul_of_nonneg_right jm
      (show 0 ≤ 30^5*4^5*H^2*(4*terminalBox S u w e o) by positivity)
    unfold M; linarith only [raw,c]
  have sq := pow_le_pow_left₀ (by positivity) bd 2
  have cmp := mul_le_mul_of_nonneg_left term (show 0 ≤ 16*(30^5*4^5)^2*H^4 by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos pm he) 2)
  unfold fee M at *; linarith only [sq,cmp]

theorem terminal_loss (m : Models U d f) (l : Large U d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ax : a ≤ x) (by' : b ≤ y) (ht : 0 < t)
    (h : x+y+t < 1) (small : x+y+t < a+b+γ*η/32) {C : ℝ} (hc : 0 < C) (k : ℕ) :
    ∀ᶠ i in along U, fee C k (rad i.R (1-x-y)) * i.H^4 * coarse i a b x y (γ*η/2) *
      coarse i a b x y (-(γ*η/8)) < (i.L x y (rad i.R t))^2 := by
  have base := m a b (a+b) (by unfold D; split_ands <;> linarith)
  have lo := m.step l (by unfold D; split_ands <;> linarith : D a b (a+b))
    (by unfold D; split_ands <;> linarith : D x (y+t) (x+(y+t))) ax (by linarith) (by linarith)
  have hi := (m.pair l (rate_rad U t) (ha.trans ax) (hb.trans by') ht.le h.le).2.pow 2
  have r : Rate U (fun i => |log (rad i.R (1-x-y))|) 0 := by
    have z := (l.const (abs_pos.mpr (show 1-x-y ≠ 0 by linarith))).mul l.linear
    rw [add_zero] at z; apply z.congr
    filter_upwards with i; rw [rad,log_exp,abs_mul,abs_neg,abs_of_pos i.pos]
  have logcost := (l.const hc).mul ((l.add (l.const (by norm_num : (0:ℝ)<1)) r).pow k)
  have cost := ((l.const (by norm_num : (0:ℝ)<16*(30^5*4^5)^2)).mul logcost).mul (l.loss.pow 4)
  have p := base.mul (rate_rad U (2*(x+y-a-b)+γ*η/2))
  have q := base.mul (rate_rad U (2*(x+y-a-b)+ -(γ*η/8)))
  apply ((cost.mul p).mul q).eventually_lt hi
  unfold face; push_cast at *; linarith only [small,ax,by',ht,lo.2]

#print axioms separated_scale
#print axioms terminal_loss
end
end ObjectiveTransport.Triple.CPZProof.Slice
