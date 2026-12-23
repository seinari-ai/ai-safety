import SharpList
import CausalRisk

/-! The paper's quartic, in the causal game with rational interventions,
fresh responses, and graph/parameter loss. -/
noncomputable section
namespace Recovery.Regime

variable (R : Regime)

def Ad := (1-R.s)/2 * R.d
def Bd := (1+R.s)/2 * R.d
def a := R.ζ + R.Ad
def b := R.ζ + R.Bd
def H := R.Ad * R.Bd
def quartic (u : ℝ) := u^4 + R.a*u^3 - (1-R.b)*R.H*u + R.H^2
def IsRoot (u : ℝ) := R.Bd < u ∧ R.quartic u = 0
def listValue (u : ℝ) := ((R.a+u)^2 + 2*(R.b+R.H/u) - (R.b+R.H/u)^2)/2

private def scale := R.params.h * R.params.k
private lemma sc_pos : 0 < R.scale := mul_pos R.params.hh (kp R.params)
private lemma sc_k : R.scale * R.params.k = R.Bd := by
  unfold scale params Bd
  dsimp
  linarith only [congrArg (R.d * ·) R.ks]
private lemma sc_sq : R.scale^2 = R.H := by
  rw [H,← R.sc_k,show R.Ad = R.params.h by unfold Ad params; dsimp; ring]
  unfold scale; ring

private lemma coords {r : ℝ} (hr : 0 < r) :
    hi R.params r = R.a + R.scale*r ∧ lo R.params r = R.b + R.H/(R.scale*r) := by
  have sum : R.params.p = R.ζ + R.params.h + R.Bd := by
    unfold params p Bd; dsimp; ring
  have sc := R.sc_pos
  have ad : R.Ad = R.params.h := by unfold Ad params; dsimp; ring
  rw [hi,lo,sum,a,b,ad,← R.sc_sq,← R.sc_k,show R.params.h*R.params.k = R.scale from rfl]
  constructor
  · ring
  · field_simp; unfold scale; ring

lemma root_iff (u : ℝ) : R.IsRoot u ↔ ∃ r, Stationary R.params r ∧ u = R.scale*r := by
  have cp := R.sc_pos
  have step (r : ℝ) : R.IsRoot (R.scale*r) ↔ Stationary R.params r := by
    rw [IsRoot,Stationary,← R.sc_k,mul_lt_mul_iff_right₀ cp]
    apply and_congr_right
    intro h
    have rp := (kp R.params).trans h
    obtain ⟨x,y⟩ := R.coords rp
    have e : R.quartic (R.scale*r) = R.scale^3*r * (r^2 * hi R.params r + lo R.params r - 1) := by
      rw [quartic,x,y,← R.sc_sq]; field_simp; ring
    rw [e,mul_eq_zero,or_iff_right (mul_pos (pow_pos cp 3) rp).ne',sub_eq_zero]
  constructor
  · intro h
    refine ⟨u/R.scale, (step _).mp ?_,(mul_div_cancel₀ u cp.ne').symm⟩
    rwa [mul_div_cancel₀ _ cp.ne']
  · rintro ⟨r,h,rfl⟩; exact (step _).mpr h

theorem unique_root : ∃! u, R.IsRoot u := by
  obtain ⟨r,hr⟩ := stationary_exists R.params
  refine ⟨_,(R.root_iff _).mpr ⟨r,hr,rfl⟩,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := (R.root_iff _).mp hu
  rw [hv.unique hr]

/-- The optimal closed-menu rule repeated on dense rational edges attains
this value as an infimum, including the original graph and parameter reports. -/
theorem exact_fixed {u : ℝ} (hu : R.IsRoot u) : R.fixedRisk = R.s * R.listValue u := by
  obtain ⟨r,h,rfl⟩ := (R.root_iff _).mp hu
  rw [fixedRisk,R.exact_relaxation]
  change R.s * sInf (fixed R.causal) = _
  rw [h.minimax R.causal (R.rich R.causal_edges),diagCost,both,listValue,
    (R.coords ((kp R.params).trans h.1)).1,(R.coords ((kp R.params).trans h.1)).2]
  ring

/-- The concrete instance of the two-world example. -/
def haslam : Regime where
  s := 1/8
  δ := 1/32
  ζ := 0
  hs := by norm_num
  small := by norm_num
  hd := by norm_num
  regret := by norm_num
  hz := by norm_num
  noise := by norm_num
  active := by norm_num

private lemma list_interval {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hcd : c ≤ d) (hd : d ≤ 1) :
    (a^2+2*c-c^2)/2 ≤ (b^2+2*d-d^2)/2 := by
  linarith only [mul_le_mul hab hab ha (ha.trans hab),
    mul_nonneg (sub_nonneg.mpr hcd) (show 0 ≤ 2-c-d by linarith)]

theorem haslam_fixed :
    haslam.fixedRisk / haslam.s ∈ Set.Ioo (0.241716963867421 : ℝ) 0.241716963867422 := by
  let l : ℝ := 0.19782420866485323
  let v : ℝ := 0.19782420866485324
  have neg : haslam.quartic l < 0 := by norm_num [quartic,H,a,b,Ad,Bd,d,haslam,l]
  have pos : 0 < haslam.quartic v := by norm_num [quartic,H,a,b,Ad,Bd,d,haslam,v]
  have con : ContinuousOn haslam.quartic (Set.Icc l v) := by unfold quartic; fun_prop
  obtain ⟨u,⟨lo,hi⟩,e⟩ := intermediate_value_Icc (by norm_num [l,v] : l ≤ v) con
    (show 0 ∈ Set.Icc _ _ from ⟨neg.le,pos.le⟩)
  have root : haslam.IsRoot u := ⟨lt_of_lt_of_le (by norm_num [Bd,d,haslam,l]) lo,e⟩
  rw [haslam.exact_fixed root,mul_div_cancel_left₀ _ haslam.hs.ne']
  have lp : 0 < l := by norm_num [l]
  have hp : 0 ≤ haslam.H := by norm_num [H,Ad,Bd,d,haslam]
  have ah : 0 ≤ haslam.a+l := by norm_num [a,Ad,d,haslam,l]
  have b1 : haslam.b + haslam.H/l ≤ 1 := by norm_num [b,H,Ad,Bd,d,haslam,l]
  have b2 := add_le_add_right (div_le_div_of_nonneg_left hp lp lo) haslam.b
  have b3 := add_le_add_right (div_le_div_of_nonneg_left hp (lp.trans_le lo) hi) haslam.b
  have a2 := add_le_add_right lo haslam.a
  have a3 := add_le_add_right hi haslam.a
  exact ⟨lt_of_lt_of_le (by norm_num [a,b,H,Ad,Bd,d,haslam,l,v]) (list_interval ah a2 b3 (b2.trans b1)),
    lt_of_le_of_lt (list_interval (ah.trans a2) a3 b2 b1) (by norm_num [a,b,H,Ad,Bd,d,haslam,l,v])⟩

/-- A finite rational implementation within 10⁻¹⁵ of optimal normalized risk. -/
def haslamQuery (b : Bool) := ask b 0.02068842 (by norm_num) (by norm_num)

theorem haslam_policy : ∃ z, FixedGuarantee haslam.causal
    (repeatPair (haslamQuery false) (haslamQuery true)) z ∧
    z < haslam.fixedRisk / haslam.s + 0.000000000000001 := by
  let t : ℚ := 0.02068842
  have hs : haslam.err (haslam.X t) + haslam.err (haslam.Y t) < 1 := by
    norm_num [t,err,X,Y,haslam]
  obtain ⟨hl,hr⟩ := haslam.ask_pair t (by norm_num [t]) (by norm_num [t])
    (by norm_num [X,haslam,t]) hs
  refine ⟨_,repeat_upper haslam.causal _ _ hs hl hr,?_⟩
  exact lt_trans (b := (0.241716963867422:ℝ)) (by norm_num [both,t,err,X,Y,haslam])
    (by linarith only [haslam_fixed.1])
end Recovery.Regime
#print axioms Recovery.Regime.unique_root
#print axioms Recovery.Regime.exact_fixed
#print axioms Recovery.Regime.haslam_fixed
#print axioms Recovery.Regime.haslam_policy
