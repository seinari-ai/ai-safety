import Pure.ObjectiveBranch
import Mathlib.Tactic.FieldSimp

/-! CPZ regularization. Minimize the tilted face on the closed triangle and
dilate the entire residual triangle. Retaining its full size transports the
whole error interval in the effective-triple test. -/
namespace ObjectiveTransport.Triple.CPZProof
open Set
noncomputable section
namespace Regularization

variable {f : Profile} {a b r : ℝ}

def blowup (f : Profile) (a b r : ℝ) : Profile := fun x y z =>
  (f (a+r*x) (b+r*y) (a+b+r*z) - face f a b) / r

lemma branch (h : Branch f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (eq : a+b+r=1) :
    Branch (blowup f a b r) := by
  have mono (c : ℝ) : Monotone (fun x => c+r*x) := fun _ _ l =>
    add_le_add_right (mul_le_mul_of_nonneg_left l hr.le) _
  have mem {x y z : ℝ} (hd : D x y z) : D (a+r*x) (b+r*y) (a+b+r*z) := by
    obtain ⟨hx,ux,hy,uy,hz,uz,hxy⟩ := hd
    unfold D
    refine ⟨by positivity,?_,by positivity,?_,by positivity,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left ux hr.le]
    · linarith [mul_le_mul_of_nonneg_left uy hr.le]
    · linarith [mul_le_mul_of_nonneg_left uz hr.le]
    · linarith [mul_le_mul_of_nonneg_left hxy hr.le]
  constructor
  · simp [blowup,face]
  · intro x y z X Y Z m n ux uy uz
    obtain ⟨lo,hi⟩ := h.step (mem m) (mem n) (mono a ux) (mono b uy) (mono (a+b) uz)
    unfold blowup
    rw [← sub_div]
    exact ⟨div_nonneg (by linarith only [lo]) hr.le, (div_le_iff₀ hr).mpr (by linarith only [hi])⟩
  · intro x y z X Y Z m n mn
    have e := mem mn
    have mn' (c u v : ℝ) : c+r*min u v = min (c+r*u) (c+r*v) := (mono c).map_min
    have mx' (c u v : ℝ) : c+r*max u v = max (c+r*u) (c+r*v) := (mono c).map_max
    simp only [mn'] at e
    have le := h.submod (mem m) (mem n) e
    simp only [blowup, mn', mx', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [le]) hr.le

lemma face_eq (f : Profile) (a b r x y : ℝ) :
    face (blowup f a b r) x y = (face f (a+r*x) (b+r*y) - face f a b) / r := by
  unfold face blowup
  rw [show a+b+r*(x+y) = a+r*x+(b+r*y) by ring]
  rfl

lemma test_eq (f : Profile) (a b : ℝ) (hr : 0 < r) (x y t s : ℝ) :
    initial f (r*t) (a+r*x) (b+r*y) + error f (r*s) (a+r*x) (b+r*y) =
      r*(initial (blowup f a b r) t x y + error (blowup f a b r) s x y) := by
  unfold initial error
  simp only [face_eq, blowup, mul_add, ← add_assoc]
  rw [show a+b+r*x+r*y+r*t = a+r*x+b+r*y+r*t by ring]
  field_simp
  ring

lemma pull_near {ρ c : ℝ} (hr : 0 < r) (eq : a+b+r=1)
    (e : Effective (blowup f a b r) c ρ) :
    ∃ x y t : ℝ, a ≤ x ∧ b ≤ y ∧ 0 < t ∧ x+y+t < 1 ∧ x+y+t < a+b+r*(3*c) ∧
      ∀ s j : ℝ, 0 ≤ s → 0 ≤ j → t ≤ s+j → s ≤ 1-x-y → 0 < initial f t x y + error f s x y + ρ*j := by
  obtain ⟨x,y,t,hx,hy,ht,xc,yc,tc,hxy,good⟩ := e
  have rt := mul_pos hr ht
  have sm : a+r*x+(b+r*y)+r*t < 1 := by
    linarith only [eq,mul_lt_mul_of_pos_left hxy hr]
  refine ⟨a+r*x,b+r*y,r*t,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity),rt,sm,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left (show x+y+t < 3*c by linarith) hr]
  intro s z hs hz lo hi
  have h₁ : t ≤ s/r+z/r := by rw [← add_div,le_div_iff₀ hr]; linarith
  have h₂ : s/r ≤ 1-x-y := (div_le_iff₀ hr).mpr (by linarith only [eq,hi])
  have res := test_eq f a b hr x y t (s/r)
  rw [mul_div_cancel₀ s hr.ne'] at res
  rw [res]
  have t := mul_pos hr (good _ _ (div_nonneg hs hr.le) (div_nonneg hz hr.le) h₁ h₂)
  rw [mul_add,← mul_assoc,mul_comm r ρ,mul_assoc ρ,mul_div_cancel₀ _ hr.ne'] at t
  exact t

/-- A global lower support on the triangular face, touching strictly before the edge. -/
lemma tilt (h : Branch f) {d α : ℝ} (uα : α < d)
    (edge : ∀ x y, 0 ≤ x → 0 ≤ y → x+y=1 → d ≤ face f x y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b < 1 ∧ face f a b ≤ α*(a+b) ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → α*(x+y-a-b) ≤ face f x y - face f a b := by
  let T := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
  have cp : IsCompact T := by
    have e : T = Icc ((0,0) : ℝ × ℝ) (1,1) ∩ {p | p.1+p.2 ≤ 1} := by
      ext ⟨x,y⟩
      exact ⟨fun ⟨hx,hy,hs⟩ => ⟨⟨⟨hx,hy⟩,show x ≤ 1 by linarith,show y ≤ 1 by linarith⟩,hs⟩,
        fun ⟨m,hs⟩ => ⟨m.1.1,m.1.2,hs⟩⟩
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have base : ((0,0) : ℝ × ℝ) ∈ T := ⟨le_rfl,le_rfl,by norm_num⟩
  obtain ⟨⟨a,b⟩,⟨ha,hb,hs⟩,minim⟩ := cp.exists_isMinOn ⟨_,base⟩
    (h.face_continuousOn.sub (continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn
      (g := fun p : ℝ × ℝ => α*(p.1+p.2)))
  change 0 ≤ a at ha; change 0 ≤ b at hb; change a+b ≤ 1 at hs
  have low : face f a b - α*(a+b) ≤ 0 := by simpa [face,h.zero] using minim base
  have strict : a+b < 1 := by
    apply hs.lt_of_ne
    intro he
    rw [he] at low
    linarith [edge a b ha hb he]
  refine ⟨a,b,ha,hb,strict,by linarith,?_⟩
  intro x y hx hy hxy
  have hm : face f a b - α*(a+b) ≤ face f x y - α*(x+y) := minim (show (x,y) ∈ T from ⟨hx,hy,hxy⟩)
  linarith only [hm]

lemma tilted_blowup {α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (eq : a+b+r=1)
    (slope : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → α*(x+y-a-b) ≤ face f x y - face f a b) :
    ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → α*(x+y) ≤ face (blowup f a b r) x y := by
  intro x y hx hy hxy
  rw [face_eq,le_div_iff₀ hr]
  have hm := slope (a+r*x) (b+r*y) (by positivity) (by positivity)
    (by linarith only [eq,mul_le_mul_of_nonneg_left hxy hr.le])
  linarith only [hm]

end Regularization
open Regularization

theorem regularize {ρ : ℝ} {f : Profile} (h : Branch f) {d : ℝ} (hd : 3/2 < d)
    (edge : ∀ x y, 0 ≤ x → 0 ≤ y → x+y=1 → d ≤ face f x y)
    (eff : ∀ g : Profile, Branch g → ∀ α : ℝ, 3/2 < α →
      (∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → α*(x+y) ≤ face g x y) → Effective g (1/4) ρ) :
    Effective f 2 ρ := by
  obtain ⟨α,hα,uα⟩ := exists_between hd
  obtain ⟨a,b,ha,hb,strict,_,slope⟩ := tilt h uα edge
  let r := 1-(a+b)
  have hr : 0 < r := sub_pos.mpr strict
  have eq : a+b+r=1 := by unfold r; ring
  obtain ⟨x,y,t,hx,hy,ht,sm,_,good⟩ := pull_near hr eq
    (eff _ (branch h ha hb hr eq) α hα (tilted_blowup ha hb hr eq slope))
  exact ⟨x,y,t,ha.trans hx,hb.trans hy,ht,by linarith,by linarith,by linarith,sm,good⟩

#print axioms regularize
end
end ObjectiveTransport.Triple.CPZProof
