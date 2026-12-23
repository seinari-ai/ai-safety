import Pure.StateMinimax

/-! A single informative observation followed by a common fair tail.
The hidden chain resets to uniform in one transition. -/
namespace Controlled.Once
open Machine State Coin Filter Topology
noncomputable section

/-- Draw the initial bit once and emit the current bit before resetting. -/
def reset (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Machine Bool Bool Bool where
  initial s := if s then p else 1-p
  edge _ b s _ := if b = s then 1/2 else 0
  initial_nn s := by cases s <;> simp [hp.1,hp.2]
  initial_sum := by simp
  edge_nn _ _ _ _ := by split <;> norm_num
  edge_sum _ s := by cases s <;> norm_num [Fintype.sum_bool]

variable {p q ε : ℝ} {hp : p ∈ Set.Icc (0:ℝ) 1} {hq : q ∈ Set.Icc (0:ℝ) 1} {k : ℕ}

private theorem affine (t : Test Bool Bool k) (w) :
    (reset p hp).accept t w = mix p ((reset 1 (by norm_num)).accept t w) ((reset 0 (by norm_num)).accept t w) := by
  induction t generalizing w with
  | stop b =>
    cases b
    · simp [accept,mix]
    let v := column (reset p hp).act 1 w
    change (reset p hp).initial ⬝ᵥ v = mix p ((reset 1 _).initial ⬝ᵥ v) ((reset 0 _).initial ⬝ᵥ v)
    simp [dotProduct,reset,mix]
  | ask a f ih =>
    simp only [accept,Fintype.sum_bool,ih,mix]; ring

theorem first (a : Bool) : (reset p hp).law [(a,true)] = p := by
  change (reset p hp).initial ⬝ᵥ (Matrix.mulVec ((reset p hp).edge a true) (1 : Bool → ℝ)) = p
  norm_num [Matrix.mulVec,dotProduct,Fintype.sum_bool,reset]

theorem channel (e : Experiment Bool Bool k) :
    (reset p hp).report e = mix p ((reset 1 (by norm_num)).report e) ((reset 0 (by norm_num)).report e) := by
  unfold report
  conv_lhs => arg 2; ext t; rw [affine]
  exact map_add e.avg (p • fun t => (reset 1 (by norm_num)).accept t [])
    ((1-p) • fun t => (reset 0 (by norm_num)).accept t []) |>.trans (by rw [map_smul,map_smul]; rfl)

theorem gap (e : Experiment Bool Bool k) :
    |(reset p hp).report e - (reset q hq).report e| ≤ |p-q| := by
  rw [channel,channel (hp:=hq)]
  have a := (reset 1 (by norm_num)).report_bounds e
  have b := (reset 0 (by norm_num)).report_bounds e
  unfold mix
  rw [show ∀ x y : ℝ, p*x+(1-p)*y-(q*x+(1-q)*y) = (p-q)*(x-y) from fun _ _ => by ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem impossible (h : |p-q| < 1-2*ε) : costs (reset p hp) (reset q hq) ε = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  rcases hz with ⟨k,e,a,b,_⟩ | ⟨e,a,b,m,n,u,v,_,_,x,y,_⟩
  · linarith [(abs_le.mp (gap (hp:=hp) (hq:=hq) e)).2]
  · have l := le_of_tendsto (u.sub v) (Eventually.of_forall fun k => (abs_le.mp (gap (hp:=hp) (hq:=hq) (e k))).2)
    linarith

#print axioms gap
#print axioms impossible
end
end Controlled.Once
