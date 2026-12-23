import Pure.ObjectiveBranchPath

/-! Choose an interval near the supremal weighted density. Each cut spends
part of the same deficit, on either directional loss or backtracking. -/
namespace ObjectiveTransport.Triple.CPZProof
open Set
noncomputable section
namespace Density
variable {f : Profile} {X Y : ℝ → ℝ} {a b c Q i j u ε κ R : ℝ}

def tilt (X Y : ℝ → ℝ) (i j : ℝ) := (X j-X i)-(Y j-Y i)

def score (f : Profile) (X Y : ℝ → ℝ) (κ i j : ℝ) :=
  (j-i) + κ*(|tilt X Y i j| - content f X Y i j - content (flip f) Y X i j)

private theorem swap (f : Profile) (X Y : ℝ → ℝ) (κ i j : ℝ) :
    score (flip f) Y X κ i j = score f X Y κ i j := by
  have e : tilt Y X i j = -tilt X Y i j := by unfold tilt; ring
  unfold score; rw [e,abs_neg,show flip (flip f) = f by rfl]; ring

private theorem steps (hf : Branch f) (p : Path f a b c Q X Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ Q) :
    j-i ≤ 2*span X Y i j ∧ span X Y i j < 1/4 := by
  have mi : i ∈ Icc 0 Q := ⟨hi,hij.trans hj⟩
  have mj : j ∈ Icc 0 Q := ⟨hi.trans hij,hj⟩
  have dx := p.mx mi mj hij; have dy := p.my mi mj hij
  obtain ⟨xi,yi,_,ei,_⟩ := p.point i mi
  obtain ⟨_,_,sm,ej,_⟩ := p.point j mj
  have sm' := sm.trans_le (min_le_right _ _)
  have s := (face_step hf xi yi dx dy (by linarith)).2
  unfold span; constructor <;> linarith only [xi,yi,sm',s,ei,ej,mul_le_mul_of_nonneg_left dx ha,mul_le_mul_of_nonneg_left dy hb]

private theorem score_le (hf : Branch f) (p : Path f a b c Q X Y) (hk : 0 < κ)
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ Q) :
    score f X Y κ i j ≤ (j-i) + κ*span X Y i j := by
  have v := content_bounds hf p hi hij hj
  have w := content_bounds hf.flip p.flip hi hij hj
  unfold score; apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ hk.le
  have t : |tilt X Y i j| ≤ span X Y i j := by
    unfold tilt span; rw [abs_le]; constructor <;> linarith [v.1,v.2,w.1,w.2]
  linarith [v.1,w.1]

/-- The three nonnegative contributions to a single cut's deficit. -/
private theorem cut (hf : Branch f) (p : Path f a b c Q X Y) (hk : 0 < κ)
    (hi : 0 ≤ i) (l : i ≤ u) (r : u ≤ j) (hj : j ≤ Q) :
    let D := score f X Y κ i u + score f X Y κ u j - score f X Y κ i j
    0 ≤ D ∧ κ*(content f X Y i j-content f X Y i u-content f X Y u j) ≤ D ∧
      κ*(|tilt X Y i u|+|tilt X Y u j|-|tilt X Y i j|) ≤ D := by
  have tiltAdd : tilt X Y i j = tilt X Y i u + tilt X Y u j := by unfold tilt; ring
  have tri : |tilt X Y i j| ≤ |tilt X Y i u| + |tilt X Y u j| := by rw [tiltAdd]; exact abs_add_le _ _
  have t := mul_le_mul_of_nonneg_left tri hk.le
  have v := mul_le_mul_of_nonneg_left (content_add hf p hi l r hj) hk.le
  have w := mul_le_mul_of_nonneg_left (content_add hf.flip p.flip hi l r hj) hk.le
  dsimp only [score]; refine ⟨?_,?_,?_⟩ <;> linarith only [t,v,w]

private theorem selected (hf : Branch f) (p : Path f a b c Q X Y) (hk : 0 < κ) (ku : κ ≤ 1)
    (he : 0 < ε) (hi : 0 ≤ i) (lt : i < j) (hj : j ≤ Q) (len : 0 < span X Y i j)
    (large : 2*κ ≤ R) (best : ∀ u v, 0 ≤ u → u ≤ v → v ≤ Q → score f X Y κ u v ≤ R*span X Y u v)
    (near : R*span X Y i j ≤ score f X Y κ i j + κ*ε*span X Y i j)
    (orient : 0 ≤ tilt X Y i j) : Flat f X Y Q i j κ ε := by
  have deficit (u) (l : i ≤ u) (r : u ≤ j) :
      score f X Y κ i u + score f X Y κ u j - score f X Y κ i j ≤ κ*ε*span X Y i j := by
    have eq : span X Y i u + span X Y u j = span X Y i j := by unfold span; ring
    linarith only [best i u hi l (r.trans hj),best u j (hi.trans l) r hj,near,congrArg (R * ·) eq]
  refine ⟨hi,hj,lt,len,?_,?_,?_⟩
  · intro u v l m r
    have su := (cut hf p hk hi l (m.trans r) hj).1
    have sv := (cut hf p hk (hi.trans l) m r hj).1
    have eq : span X Y i u + span X Y u v + span X Y v j = span X Y i j := by unfold span; ring
    have nn : 0 ≤ span X Y u v := by
      have l1 := (content_bounds hf p (hi.trans l) m (r.trans hj))
      have l2 := (content_bounds hf.flip p.flip (hi.trans l) m (r.trans hj))
      unfold span; linarith [l1.1,l1.2,l2.1,l2.2]
    linarith only [su,sv,near,congrArg (R * ·) eq,best i u hi l ((m.trans r).trans hj),
      best v j ((hi.trans l).trans m) r hj,score_le hf p hk (hi.trans l) m (r.trans hj),
      mul_le_mul_of_nonneg_right large nn,mul_le_mul_of_nonneg_right ku (mul_pos he len).le]
  · intro u v l m r
    have a := (cut hf p hk hi l (m.trans r) hj).2.2
    have b := (cut hf p hk (hi.trans l) m r hj).2.2
    have eq : span X Y i u + span X Y u v + span X Y v j = span X Y i j := by unfold span; ring
    have cap : |tilt X Y i u|+|tilt X Y u v|+|tilt X Y v j|-|tilt X Y i j| ≤ ε*span X Y i j := by
      apply le_of_mul_le_mul_left _ hk
      linarith only [a,b,best i u hi l ((m.trans r).trans hj),best u v (hi.trans l) m (r.trans hj),
        best v j ((hi.trans l).trans m) r hj,near,congrArg (R * ·) eq]
    rw [abs_of_nonneg orient] at cap
    have s := le_abs_self (tilt X Y i u); have t := le_abs_self (tilt X Y v j)
    have z := abs_nonneg (tilt X Y u v)
    unfold tilt at *; linarith only [cap,s,t,z]
  · intro u v l m r
    have d := (cut hf p hk hi l (m.trans r) hj).1
    have t := (cut hf p hk (hi.trans l) m r hj).2.1
    have eq : span X Y i u + span X Y u v + span X Y v j = span X Y i j := by unfold span; ring
    apply le_of_mul_le_mul_left _ hk
    linarith only [d,t,best i u hi l ((m.trans r).trans hj),best u v (hi.trans l) m (r.trans hj),
      best v j ((hi.trans l).trans m) r hj,near,congrArg (R * ·) eq]

end Density
open Density

theorem flat {f : Profile} {a b c Q : ℝ} {X Y : ℝ → ℝ} (hf : Branch f)
    (hp : Path f a b c Q X Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∃ i j : ℝ,
      Flat f X Y Q i j κ ε ∨ Flat (flip f) Y X Q i j κ ε := by
  let κ := min (Q/10) 1
  have pq := hp.pos
  have hk : 0 < κ := lt_min (by linarith) zero_lt_one
  have ku : κ ≤ 1 := min_le_right _ _
  let S := {w : ℝ | ∃ i j, 0 ≤ i ∧ i < j ∧ j ≤ Q ∧ w = score f X Y κ i j / span X Y i j}
  have pos {i j} (l : 0 ≤ i) (m : i < j) (r : j ≤ Q) : 0 < span X Y i j := by
    linarith [(steps hf hp ha hb l m.le r).1]
  have bd : BddAbove S := by
    refine ⟨2+κ,?_⟩; rintro _ ⟨i,j,l,m,r,rfl⟩
    apply (div_le_iff₀ (pos l m r)).mpr
    linarith only [score_le hf hp hk l m.le r,(steps hf hp ha hb l m.le r).1]
  have h0 : score f X Y κ 0 Q / span X Y 0 Q ∈ S := ⟨0,Q,le_rfl,pq,le_rfl,rfl⟩
  have high : 2*κ ≤ sSup S := by
    refine le_trans ((le_div_iff₀ (pos le_rfl pq le_rfl)).mpr ?_) (le_csSup bd h0)
    have v := (content_bounds hf hp le_rfl pq.le le_rfl).2
    have w := (content_bounds hf.flip hp.flip le_rfl pq.le le_rfl).2
    have z : content f X Y 0 Q + content (flip f) Y X 0 Q ≤ span X Y 0 Q := by unfold span; linarith
    have u := (steps hf hp ha hb le_rfl pq.le le_rfl).2
    have hq : κ ≤ Q/10 := min_le_left _ _
    unfold score
    linarith only [mul_le_mul_of_nonneg_left z hk.le,mul_lt_mul_of_pos_left u hk,
      mul_nonneg hk.le (abs_nonneg (tilt X Y 0 Q)),hq,hk]
  have best (i j : ℝ) (l : 0 ≤ i) (m : i ≤ j) (r : j ≤ Q) : score f X Y κ i j ≤ sSup S*span X Y i j := by
    rcases m.eq_or_lt with eq|lt
    · subst j; simp [score,tilt,span,content,dir,face]
    exact (div_le_iff₀ (pos l lt r)).mp (le_csSup bd ⟨i,j,l,lt,r,rfl⟩)
  refine ⟨κ,hk,fun ε he => ?_⟩
  obtain ⟨_,⟨i,j,l,m,r,rfl⟩,hi⟩ := exists_lt_of_lt_csSup ⟨_,h0⟩ (sub_lt_self (sSup S) (mul_pos hk he))
  have len := pos l m r
  have near : sSup S*span X Y i j ≤ score f X Y κ i j + κ*ε*span X Y i j := by
    linarith only [(lt_div_iff₀ len).mp hi]
  refine ⟨i,j,?_⟩
  rcases le_total 0 (tilt X Y i j) with h|h
  · exact .inl (selected hf hp hk ku he l m r len high best near h)
  · have eq (u v) : span Y X u v = span X Y u v := add_comm _ _
    refine .inr (selected hf.flip hp.flip hk ku he l m r (by rwa [eq]) high ?_ ?_ ?_)
    · intro u v a b c; rw [Density.swap,eq]; exact best u v a b c
    · rwa [Density.swap,eq]
    · unfold tilt at *; linarith only [h]

#print axioms flat
end
end ObjectiveTransport.Triple.CPZProof
