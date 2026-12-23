import Universal.Cylinder

/-! # A smooth price off the rim and a supporting envelope on the rim
The first price merges every rim segment. Its exact regret has three square
terms. The second price splits the requested segments. Its normal coefficients
can be arbitrarily large, but the envelope is attained everywhere.
-/
noncomputable section
open Set TopologicalSpace
open scoped Classical
namespace Universal.Cylinder

private def X (i : Fin 3) : Row E := AffineMap.proj i
private def C (a : ℝ) := AffineMap.const ℝ E a

def ratio (q : E) := depth q / (2 - q 1)

theorem denom {q} (hq : q ∈ body) : 0 < 2 - q 1 := by linarith [hq.2.1.2]

theorem ratio_eq {q} (hq : q ∈ body) : ratio q * (2 - q 1) = depth q :=
  div_mul_cancel₀ _ (denom hq).ne'

theorem ratio_le {q} (hq : q ∈ body) : ratio q ≤ 1 := by
  rw [ratio,div_le_iff₀ (denom hq),depth]
  linarith [hq.2.1.2,hq.2.2.1.2,sq_nonneg (q 0)]

def smooth (q : E) : Row E :=
  (3 - 2 * ratio q) • ((2*q 0) • X 0 - C (q 0^2)) + (2*q 2) • X 2 - C (q 2^2) +
  (2*ratio q) • X 2 - (ratio q)^2 • (C 2 - X 1)

private theorem smooth_val (q p : E) : smooth q p =
    (3 - 2 * ratio q) * (2*q 0*p 0 - q 0^2) + 2*q 2*p 2 - q 2^2 +
    2*ratio q*p 2 - (ratio q)^2 * (2 - p 1) := rfl

theorem smooth_gap {p} (hp : p ∈ body) (q : E) : smooth p p - smooth q p =
    (3 - 2 * ratio q) * (p 0 - q 0)^2 + (p 2 - q 2)^2 +
    (2 - p 1) * (ratio p - ratio q)^2 := by
  rw [smooth_val,smooth_val]
  have h := ratio_eq hp
  unfold depth at h
  linarith only [congrArg (fun t => (2*ratio p - 2*ratio q) * t) h]

theorem smooth_le {p q} (hp : p ∈ body) (hq : q ∈ body) : smooth q p ≤ smooth p p := by
  rw [← sub_nonneg,smooth_gap hp]
  have h : 0 ≤ 3 - 2 * ratio q := by linarith [ratio_le hq]
  exact add_nonneg (add_nonneg (mul_nonneg h (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (denom hp).le (sq_nonneg _))

/-- The smooth part can tie distinct points precisely on one rim segment. -/
theorem tied {p q} (hp : p ∈ body) (hq : q ∈ body) (h : smooth p p ≤ smooth q p) :
    p = q ∨ ∃ x y v : I, p = rim x y ∧ q = rim x v := by
  rw [← sub_nonpos,smooth_gap hp] at h
  have h₀ : 0 < 3 - 2 * ratio q := by linarith [ratio_le hq]
  have ha := mul_nonneg h₀.le (sq_nonneg (p 0 - q 0))
  have hb := sq_nonneg (p 2 - q 2)
  have hc := mul_nonneg (denom hp).le (sq_nonneg (ratio p - ratio q))
  have hx : p 0 = q 0 := by
    by_contra ne
    linarith only [h,hb,hc,mul_pos h₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  have hz : p 2 = q 2 := by
    by_contra ne
    linarith only [h,ha,hc,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have ht : ratio p = ratio q := by
    by_contra ne
    linarith only [h,ha,hb,mul_pos (denom hp) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  have hd : depth p = depth q := by rw [depth,depth,hx,hz]
  by_cases e : depth p = 0
  · right
    refine ⟨⟨p 0,hp.1⟩,⟨p 1,hp.2.1⟩,⟨q 1,hq.2.1⟩,(rim_eq hp e).symm,?_⟩
    rw [show (⟨p 0,hp.1⟩ : I) = ⟨q 0,hq.1⟩ from Subtype.ext hx]
    exact (rim_eq hq (hd.symm.trans e)).symm
  left
  have nt : ratio p ≠ 0 := div_ne_zero e (denom hp).ne'
  have eq : 2 - p 1 = 2 - q 1 := mul_left_cancel₀ nt (by rw [ratio_eq hp,ht,ratio_eq hq,hd])
  have hy : p 1 = q 1 := by linarith
  funext i; fin_cases i <;> assumption

theorem smooth_mark (S : Set I) (p : E) : smooth (mark S p) = smooth p := by
  have h : ratio (mark S p) = ratio p := by
    by_cases he : depth p = 0
    · simp only [ratio,mark_depth,he,zero_div]
    · rw [mark,if_neg (fun eq => he eq.1)]
  simp only [smooth,h,mark_x,mark_z]

namespace Layers
variable {S : Set I} (L : Layers S)

abbrev Data := I × I × I × I

/-- A tangential row minus a nonnegative multiple of distance to a supporting plane. -/
def plane (b : Data) (r : ℝ) : Row E :=
  C b.1.val + b.2.1.val • ((2*b.2.2.1.val) • X 1 - C (b.2.2.1.val^2)) -
    r • (X 2 - (2*b.2.2.2.val) • X 0 + C (b.2.2.2.val^2))

theorem plane_eval (b : Data) (r : ℝ) (p : E) : plane b r p =
    b.1.val + b.2.1.val * (2*b.2.2.1.val*p 1 - b.2.2.1.val^2) -
    r * (depth p + (p 0 - b.2.2.2.val)^2) := by
  change b.1.val + b.2.1.val * (2*b.2.2.1.val*p 1 - b.2.2.1.val^2) -
    r * (p 2 - 2*b.2.2.2.val*p 0 + b.2.2.2.val^2) = _
  unfold depth; ring

def feasible (t : Data × ℝ) := 0 ≤ t.2 ∧ ∀ x y : I, plane t.1 t.2 (rim x y) ≤ L.target x y

def Good (a : Row E) := ∃ t, L.feasible t ∧ a = plane t.1 t.2

theorem cap {a : Row E} (ha : L.Good a) (x y : I) : a (rim x y) ≤ L.target x y := by
  obtain ⟨_,h,rfl⟩ := ha
  exact h.2 _ _

private def root : Data := (zero,zero,zero,zero)

theorem flat (p : E) : plane root 0 p = 0 := by simp [plane_eval,root,zero]

theorem admissible : L.feasible (root,0) :=
  ⟨le_rfl,fun x y => (flat _).trans_le (L.target_nonneg x y)⟩

/-- The normal is chosen at the individual anchor. -/
theorem tangent (u v : I) : ∃ a, L.Good a ∧ ∀ y : I,
    a (rim u y) = L.target u y - L.scale u * (y.val - v.val)^2 := by
  obtain ⟨r,hr,h⟩ := L.suppress u
  let b : Data := (⟨L.low u,sub_nonneg.mpr (Sites.dy_le _),sub_le_self _ (Sites.dy_pos _).le⟩,
    ⟨L.scale u,(L.scale_bounds u).1,by linarith [(L.scale_bounds u).2,Sites.dy_le (L.rank u)]⟩,v,u)
  have he (x y : I) : plane b r (rim x y) =
      L.target u y - L.scale u * (y.val-v.val)^2 - r * (x.val-u.val)^2 := by
    rw [plane_eval]
    change L.low u + L.scale u * (2*v.val*y.val - v.val^2) -
      r * (x.val^2 - x.val^2 + (x.val-u.val)^2) = _
    unfold target; ring
  refine ⟨plane b r,⟨(b,r),⟨hr,fun x y => ?_⟩,rfl⟩,by intro y; simp [he]⟩
  change plane b r (rim x y) ≤ _
  rw [he]
  have hs := mul_nonneg (L.scale_bounds u).1 (sq_nonneg (y.val-v.val))
  rcases lt_or_ge (L.rank x) (L.rank u) with hl | hg
  · linarith only [hs,h x hl,L.target_le u y,L.target_nonneg x y]
  · linarith only [hs,L.ordered hg y,mul_nonneg hr (sq_nonneg (x.val-u.val))]

theorem plane_cont (p : E) : Continuous fun t : Data × ℝ => plane t.1 t.2 p := by
  simp only [plane_eval]; fun_prop

theorem closed_feasible : IsClosed {t | L.feasible t} := by
  change IsClosed ({t : Data × ℝ | 0 ≤ t.2} ∩ {t | ∀ x y : I, plane t.1 t.2 (rim x y) ≤ L.target x y})
  refine (isClosed_le continuous_const continuous_snd).inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (plane_cont _) continuous_const

/-- At positive depth every competitive plane has bounded normal. -/
theorem deep {p} (hp : p ∈ body) (hd : 0 < depth p) :
    ∃ a, L.Good a ∧ ∀ b, L.Good b → b p ≤ a p := by
  let K := (univ : Set Data) ×ˢ Icc 0 (2 / depth p)
  have hk : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hn : (root,(0:ℝ)) ∈ K ∩ {t | L.feasible t} :=
    ⟨⟨mem_univ _,le_rfl,div_nonneg (by norm_num) hd.le⟩,L.admissible⟩
  obtain ⟨c,hc,hmax⟩ := (hk.inter_right L.closed_feasible).exists_isMaxOn ⟨_,hn⟩
    (plane_cont p).continuousOn
  refine ⟨_,⟨c,hc.2,rfl⟩,?_⟩
  rintro a ⟨⟨b,r⟩,h,rfl⟩
  change plane b r p ≤ plane c.1 c.2 p
  have hr : 0 ≤ r := h.1
  rcases le_or_gt r (2 / depth p) with le | gt
  · exact isMaxOn_iff.mp hmax (b,r) ⟨⟨mem_univ _,hr,le⟩,h⟩
  refine le_trans ?_ ((flat p).symm.le.trans (isMaxOn_iff.mp hmax _ hn))
  rw [plane_eval]
  have hx : 2*b.2.2.1.val*p 1 - b.2.2.1.val^2 ≤ 1 := by
    linarith [sq_nonneg (p 1 - b.2.2.1.val),square ⟨p 1,hp.2.1⟩]
  have hy := mul_le_of_le_one_right b.2.1.property.1 hx
  linarith only [b.1.property.2,b.2.1.property.2,hy,(div_lt_iff₀ hd).mp gt,
    mul_nonneg hr (sq_nonneg (p 0-b.2.2.2.val))]

/-- Tie-breaking at the rim prescribes the vertical regret curve. -/
def fits (p : E) (a : Row E) := L.Good a ∧ (∀ b, L.Good b → b p ≤ a p) ∧
  ∀ x y v : I, p = rim x v → a (rim x y) = L.target x y - L.scale x * (y.val-v.val)^2

theorem obtain_row (p : E) : ∃ a, p ∈ body → L.fits p a := by
  by_cases hp : p ∈ body
  · rcases (depth_nonneg hp).eq_or_lt with e | h
    · obtain ⟨x,v,he⟩ : ∃ x v, p = rim x v := ⟨_,_,(rim_eq hp e.symm).symm⟩
      subst p
      obtain ⟨a,ha,h⟩ := L.tangent x v
      refine ⟨a,fun _ => ⟨ha,?_,?_⟩⟩
      · intro b hb
        simpa [h] using L.cap hb x v
      · intro u y w he
        have hx : x = u := Subtype.ext (congrFun he 0)
        have hv : v = w := Subtype.ext (congrFun he 1)
        subst u w
        exact h y
    · obtain ⟨a,ha,hb⟩ := L.deep hp h
      refine ⟨a,fun _ => ⟨ha,hb,fun x _ v he => ?_⟩⟩
      rw [he,show depth (rim x v) = 0 from sub_self _] at h
      exact (lt_irrefl _ h).elim
  exact ⟨0,fun h => (hp h).elim⟩

def pick (p : E) := (L.obtain_row p).choose

theorem chosen {p} (hp : p ∈ body) : L.fits p (L.pick p) := (L.obtain_row p).choose_spec hp

theorem at_rim (x y v : I) : L.pick (mark S (rim x v)) (rim x y) =
    L.target x y - L.scale x * (y.val-v.val)^2 := by
  rw [mark_rim]; split
  · exact (L.chosen (rim_mem x v)).2.2 x y v rfl
  · rename_i hn
    rw [(L.chosen (rim_mem x zero)).2.2 x y zero rfl,scale,if_neg hn,zero_mul,zero_mul]

theorem chosen_good {p} (hp : p ∈ body) : L.Good (L.pick (mark S p)) := by
  rcases (depth_nonneg hp).eq_or_lt with e | h
  · rw [← rim_eq hp e.symm,mark_rim]; split <;> exact (L.chosen (rim_mem _ _)).1
  · rw [mark_deep S h]; exact (L.chosen hp).1

theorem weak : Weak S L.pick := by
  intro p hp q hq
  rcases (depth_nonneg hp).eq_or_lt with e | h
  · rw [← rim_eq hp e.symm,L.at_rim,sub_self,sq (0:ℝ),zero_mul,mul_zero,sub_zero]
    exact L.cap (L.chosen_good hq) _ _
  · rw [mark_deep S h]
    exact (L.chosen hp).2.1 _ (L.chosen_good hq)

def total (p : E) := smooth p + L.pick p

theorem strict : Strict S L.total := by
  intro p hp q hq ne
  change smooth (mark S q) p + L.pick (mark S q) p < smooth (mark S p) p + L.pick (mark S p) p
  rw [smooth_mark,smooth_mark]
  rcases (smooth_le hp hq).lt_or_eq with lt | he
  · exact add_lt_add_of_lt_of_le lt (L.weak p hp q hq)
  refine add_lt_add_of_le_of_lt he.le ?_
  rcases tied hp hq he.ge with e | ⟨x,y,v,rfl,rfl⟩
  · exact (ne (congrArg _ e)).elim
  have hx : x ∈ S := by
    by_contra h
    exact ne (by simp [h])
  have hy : y.val ≠ v.val := fun h => ne (by rw [show y = v from Subtype.ext h])
  rw [L.at_rim,L.at_rim,sub_self,sq (0:ℝ),zero_mul,mul_zero,sub_zero]
  exact sub_lt_self _ (mul_pos (L.scale_pos hx) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)))

end Layers
end Universal.Cylinder
