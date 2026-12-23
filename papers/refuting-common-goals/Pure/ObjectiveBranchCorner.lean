import Pure.ObjectiveBranchPath
import Pure.ObjectiveSlopes

/-! A single good corner replaces CPZ's logarithmic averaging. Failure of
the high-low estimate decreases an excess slope by a fixed amount; the
superadditive directional content pays for the other error at every split. -/
namespace ObjectiveTransport.Triple.CPZProof
open Set
noncomputable section

variable {f : Profile} {a b c Q i j κ ε : ℝ} {X Y : ℝ → ℝ}

/-- Vertical increment at fixed first and third coordinates. -/
def inc (f : Profile) (x y v w : ℝ) := f x w (x+y) - f x v (x+y)

theorem inc_le (hf : Branch f) {x y u v w z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xu : x ≤ u) (yv : y ≤ v) (vw : v ≤ w) (wz : w ≤ z) (room : u+v ≤ 1) (hz : z ≤ 1) :
    inc f u v w z ≤ inc f x y w z := by
  have h := hf.submod (x := x) (y := z) (z := x+y) (X := u) (Y := w) (Z := u+v)
    (by unfold D; grind) (by unfold D; grind) (by unfold D; grind)
  rw [max_eq_right xu,max_eq_left wz,max_eq_right (add_le_add xu yv),
    min_eq_left xu,min_eq_right wz,min_eq_left (add_le_add xu yv)] at h
  unfold inc; linarith

/-- The content loss at one split pays for every subinterval of its tail. -/
theorem cornerLoss (hf : Branch f) {x y u v w z Z E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xu : x ≤ u) (yv : y ≤ v) (vw : v ≤ w) (wz : w ≤ z) (zz : z ≤ Z)
    (room : u+v ≤ 1) (hZ : Z ≤ 1) (xw : x+w ≤ 1)
    (loss : dir f x y Z ≤ dir f x y v + dir f u v Z + E) :
    dir f x w z - inc f u v w z ≤ E := by
  have pre := inc_le hf hx hy xu yv le_rfl vw room (by linarith)
  have post := inc_le hf hx hy xu yv (vw.trans wz) zz room hZ
  have down := inc_le hf hx hy le_rfl (yv.trans vw) le_rfl wz
    xw (zz.trans hZ)
  unfold inc at pre post down ⊢; unfold dir face at loss ⊢; linarith

theorem shiftCost (hf : Branch f) {x y u v w z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xu : x ≤ u) (yv : y ≤ v) (vw : v ≤ w) (wz : w ≤ z) (room : u+v ≤ 1) (hz : z ≤ 1) :
    inc f x y w z - inc f u v w z ≤ 2*(u-x)+(v-y) := by
  have h := hf.step (x := x) (y := w) (z := x+y) (X := u) (Y := w) (Z := u+v)
    (by unfold D; grind) (by unfold D; grind) xu le_rfl (by linarith)
  have h' := hf.step (x := x) (y := z) (z := x+y) (X := u) (Y := z) (Z := u+v)
    (by unfold D; grind) (by unfold D; grind) xu le_rfl (by linarith)
  unfold inc; linarith [h.2,h'.1]

theorem nearCoord (g : Flat f X Y Q i j κ ε) (hk : 0 < κ)
     {l : ℝ} (il : i ≤ l) (lj : l ≤ j) (Z : ℝ → ℝ) (mono : MonotoneOn Z (Icc 0 Q))
    {z : ℝ} (lo : Z l ≤ z) (hi : z ≤ Z j)
    (a : ∀ z, Z i ≤ z → z ≤ Z j → ∃ v ∈ Icc i j, Z v ≤ z ∧ κ*(z-Z v) ≤ 2*ε*span X Y i j) :
    ∃ v, l ≤ v ∧ v ≤ j ∧ Z v ≤ z ∧ z-Z v ≤ 2/κ*ε*span X Y i j := by
  have ml : l ∈ Icc 0 Q := ⟨g.start.trans il,lj.trans g.stop⟩
  have mi : i ∈ Icc 0 Q := ⟨g.start,g.pos.le.trans g.stop⟩
  obtain ⟨v,hv,vz,dist⟩ := a z ((mono mi ml il).trans lo) hi
  have mv : v ∈ Icc 0 Q := ⟨g.start.trans hv.1,hv.2.trans g.stop⟩
  have bd : z-Z v ≤ 2/κ*ε*span X Y i j := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hk]; linarith
  rcases le_total l v with h|h
  · exact ⟨v,h,hv.2,vz,bd⟩
  · exact ⟨l,le_rfl,lj,lo,by linarith [mono mv ml h]⟩

theorem cornerDir (hf : Branch f) (p : Path f a b c Q X Y) (g : Flat f X Y Q i j κ ε)
    (hk : 0 < κ) (he : 0 < ε) {l t : ℝ} (il : i ≤ l) (lj : l ≤ j) (ht : 0 < t) (small : 2*t ≤ Y j-Y l) :
    -(3+6/κ)*ε*span X Y i j ≤ initial f t (X l) (Y l+t) := by
  have mi : l ∈ Icc 0 Q := ⟨g.start.trans il,lj.trans g.stop⟩
  have mj : j ∈ Icc 0 Q := ⟨g.start.trans g.pos.le,g.stop⟩
  obtain ⟨x,y,_,_⟩ := p.point _ mi
  obtain ⟨xj,yj,sz,_⟩ := p.point _ mj
  have lm := (lt_min_iff.mp sz).2
  have xx := p.mx mi mj lj
  obtain ⟨u,lu,uj,vw,diff⟩ := nearCoord g hk il lj Y p.my (le_add_of_nonneg_right ht.le)
    (by linarith : Y l+t ≤ Y j) (fun _ => approxY p g hk he)
  have mu : u ∈ Icc 0 Q := ⟨g.start.trans (il.trans lu),uj.trans g.stop⟩
  have xu := p.mx mi mu lu
  have yv := p.my mi mu lu
  have room : X u+Y u ≤ 1 := by linarith [(lt_min_iff.mp (p.point u mu).2.2.1).2]
  have loss := cornerLoss hf x y xu yv vw (le_add_of_nonneg_right ht.le)
    (show Y l+t+t ≤ Y j by linarith) room (by linarith) (by linarith) (g.loss l u il lu uj)
  let h := min (X u) (X l+t)
  have h0 : X l ≤ h := le_min xu (by linarith)
  have hl : h ≤ X u := min_le_left _ _
  have hr : h ≤ X l+t := min_le_right _ _
  have cost := shiftCost hf (x.trans h0) (y.trans yv) hr vw le_rfl (le_add_of_nonneg_right ht.le)
    (by linarith) (by linarith)
  have down := inc_le hf (x.trans h0) (y.trans yv) hl le_rfl vw (le_add_of_nonneg_right ht.le)
    room (by linarith)
  have head : X l+t-h ≤ Y l+t-Y u + ε*span X Y i j := by
    rcases min_choice (X u) (X l+t) with hl|hl
    · unfold h; rw [hl]; linarith [g.slope l u il lu uj]
    · unfold h; rw [hl]; linarith [mul_pos he g.length]
  have init := initial_dir hf x (show 0 ≤ Y l+t by linarith) ht.le (by linarith)
  have eq : dir f (X l+t) (Y l+t) (Y l+t+t) = inc f (X l+t) (Y l+t) (Y l+t) (Y l+t+t) := rfl
  rw [eq] at init
  rw [neg_mul,neg_mul,add_mul,add_mul,show 6/κ = 3*(2/κ) by ring]
  linarith only [cost,down,loss,head,diff,init]

/-- Starting at any point of the chosen chain interval, a step of length s
can be shadowed from the southwest, with a single budget for both errors. -/
theorem shadow (p : Path f a b c Q X Y) (g : Flat f X Y Q i j κ ε)
    (hk : 0 < κ) (he : 0 < ε) {l s : ℝ} (il : i ≤ l) (lj : l ≤ j) (hs : 0 ≤ s)
    (room : X l+s ≤ X j) : ∃ v, l ≤ v ∧ v ≤ j ∧ X v ≤ X l+s ∧ Y v ≤ Y l+s ∧
      X l+s-X v ≤ (1+2/κ)*ε*span X Y i j := by
  have pe := mul_pos he g.length
  rw [add_mul,one_mul,add_mul]
  rcases le_total s (ε*span X Y i j) with h|h
  · have nn : 0 ≤ 2/κ*ε*span X Y i j := by have := g.length; positivity
    exact ⟨l,le_rfl,lj,by linarith,by linarith,by linarith⟩
  obtain ⟨v,lv,vj,xv,d⟩ := nearCoord g hk il lj X p.mx
    (show X l ≤ X l+s-ε*span X Y i j by linarith) (by linarith) (fun _ => approxX p g hk he)
  exact ⟨v,lv,vj,by linarith,by linarith [g.slope l v il lv vj],by linarith⟩

def excess (f : Profile) (X Y : ℝ → ℝ) (b u t : ℝ) :=
  face f (X u) (Y u+t) - face f (X u) (Y u) - b*t

/-- The sum of the forward lengths at the original and shifted bases is
at least twice the initial length. Compare both to the selected slope. -/
theorem shadowBound (hf : Branch f) (p : Path f a b c Q X Y) (g : Flat f X Y Q i j κ ε)
    (hk : 0 < κ) (he : 0 < ε) (ha : 0 ≤ a) {l s t B γ L : ℝ}
    (il : i ≤ l) (lj : l ≤ j) (hs : 0 ≤ s) (ht : 0 < t) (room : X l+t ≤ X j)
    (lim : X l+(Y l+t)+s ≤ 1) (pt : 0 ≤ excess f X Y b l t) (pg : 0 < γ)
    (cap : B*t ≤ L/4) (len : t+s ≤ B*t)
    (slope : ∀ v z : ℝ, l ≤ v → v ≤ j → X v ≤ X l+t → 0 ≤ z → z ≤ L → z ≤ B*t →
      excess f X Y b l t*z ≤ (excess f X Y b v z + γ*t)*t) :
    (a+b-3)*s - 2*γ*t - a*((1+2/κ)*ε*span X Y i j) ≤ 2*error f s (X l) (Y l+t) := by
  have ml : l ∈ Icc 0 Q := ⟨g.start.trans il,lj.trans g.stop⟩
  obtain ⟨x,y,_,eq,up⟩ := p.point _ ml
  have vs := slope l (t+s) le_rfl lj (by linarith) (by linarith) (by linarith) len
  have v : excess f X Y b l t * (t+s) ≤ (excess f X Y b l (t+s)+γ*t)*t := vs
  have E := mul_nonneg ha (show 0 ≤ (1+2/κ)*ε*span X Y i j by have := g.length; positivity)
  rcases le_total t s with ts|st
  · have hi : 2*excess f X Y b l t ≤ excess f X Y b l (t+s)+γ*t := by
      apply le_of_mul_le_mul_right _ ht
      linarith only [v,mul_le_mul_of_nonneg_left ts pt]
    have good := up (X l+s) (Y l+t) (by linarith) (by linarith) (by linarith)
    unfold excess at hi; rw [← add_assoc] at hi
    unfold error; linarith only [hi,good,eq,E,mul_pos pg ht]
  obtain ⟨u,lu,uj,xu,yu,d⟩ := shadow p g hk he il lj hs (by linarith)
  have mu : u ∈ Icc 0 Q := ⟨g.start.trans (il.trans lu),uj.trans g.stop⟩
  obtain ⟨xx,yy,_,eq',_⟩ := p.point _ mu
  have ylu := p.my ml mu lu
  let z := Y l+t-Y u
  have sz : t-s ≤ z := by unfold z; linarith
  have zt : z ≤ t := by unfold z; linarith
  have h := slope u z lu uj (by linarith) (by linarith) (by linarith) (by linarith)
  have hi : 2*excess f X Y b l t ≤ excess f X Y b l (t+s) + excess f X Y b u z + 2*γ*t := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [v,h,mul_le_mul_of_nonneg_left sz pt]
  have grow := (face_step hf xx (show 0 ≤ Y l+t by linarith) xu le_rfl (by linarith)).1
  unfold excess at hi; rw [show Y u+z = Y l+t by unfold z; ring,← add_assoc] at hi
  unfold z at hi; unfold error
  linarith only [hi,eq,eq',grow,mul_le_mul_of_nonneg_left d ha,lu]

/-- An interval with appreciable vertical extent. The comparison scale s
may start at zero; the discount ρ pays for the part below t. -/
theorem corner {δ ρ : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (gap : 3 < a+b)
    (hk : 0 < κ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : Profile} {c Q i j ε : ℝ} {X Y : ℝ → ℝ},
      Branch f → Path f a b c Q X Y → Flat f X Y Q i j κ ε → 0 < ε → ε ≤ η →
      δ*span X Y i j ≤ Y j-Y i → Effective f c ρ := by
  let γ := min (a+b-3) ρ / 8
  have gp : 0 < a+b-3 := by linarith
  have hg : 0 < γ := by unfold γ; positivity
  have ga : 8*γ ≤ a+b-3 := by unfold γ; linarith [min_le_left (a+b-3) ρ]
  have gr : 8*γ ≤ ρ := by unfold γ; linarith [min_le_right (a+b-3) ρ]
  let B := 1+1/γ
  have hb' : 1 ≤ B := by unfold B; linarith [show 0 < 1/γ by positivity]
  obtain ⟨r,hr,stop⟩ := slopeTree hg hb'
  let C := 3+6/κ+a*(1+2/κ)
  have pc : 0 < C := by unfold C; positivity
  refine ⟨min (δ/4) (γ*(r*δ)/C),by positivity,?_⟩
  intro f c Q i j ε X Y hf p g he le dy
  obtain ⟨sm,err⟩ := le_min_iff.mp le
  have mi : i ∈ Icc 0 Q := ⟨g.start,g.pos.le.trans g.stop⟩
  have mj : j ∈ Icc 0 Q := ⟨g.start.trans g.pos.le,g.stop⟩
  obtain ⟨xi,yi,_,_⟩ := p.point _ mi
  obtain ⟨xj,yj,sz,_⟩ := p.point _ mj
  obtain ⟨sc,small⟩ := lt_min_iff.mp sz
  let L := δ*span X Y i j
  have pl : 0 < L := mul_pos hd g.length
  change L ≤ _ at dy
  have vl : ε*span X Y i j ≤ L/4 := by unfold L; linarith [mul_le_mul_of_nonneg_right sm g.length.le]
  let W := excess f X Y b
  have bd (u : ℝ) (iu : i ≤ u) (uj : u ≤ j) (v : ℝ) (hv : 0 ≤ v) (vL : v ≤ L) :
      0 ≤ W u v ∧ W u v ≤ 2*v := by
    have mu : u ∈ Icc 0 Q := ⟨g.start.trans iu,uj.trans g.stop⟩
    obtain ⟨x,y,sz,eq,up⟩ := p.point _ mu
    have h := le_add_of_nonneg_right hv (a := Y u)
    have room : X u+(Y u+v) ≤ 1 := by linarith [(lt_min_iff.mp sz).2]
    unfold W excess
    constructor
    · linarith only [eq,up _ _ le_rfl h room]
    · linarith only [(face_step hf x y le_rfl h room).2,mul_nonneg hb hv]
  obtain ⟨u,t,iu,uj,xu,lo,cap,slope⟩ := stop W X L i j pl g.pos.le bd
  have pt := (mul_pos hr pl).trans_le lo
  have q := (le_mul_of_one_le_left pt.le hb').trans cap
  have mu : u ∈ Icc 0 Q := ⟨g.start.trans iu,uj.trans g.stop⟩
  obtain ⟨x,y,_,eq,up⟩ := p.point _ mu
  have vert : 2*t ≤ Y j-Y u := by linarith [g.slope i u le_rfl iu uj]
  have horiz : X u+t ≤ X j := by linarith [g.slope i j le_rfl g.pos.le le_rfl]
  have bound := bd u iu uj t pt.le (by linarith)
  have dir := cornerDir hf p g hk he iu uj pt vert
  have loss : C*ε*span X Y i j ≤ γ*t := by
    rw [le_div_iff₀ pc] at err
    unfold L at lo; linarith only [mul_le_mul_of_nonneg_right err g.length.le,mul_le_mul_of_nonneg_left lo hg.le]
  have pay := mul_nonneg ha (show 0 ≤ (1+2/κ)*ε*span X Y i j by have := g.length; positivity)
  unfold C at loss
  refine ⟨X u,Y u+t,t,x,by linarith,pt,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro s z hs hz ts room
  have pos := mul_pos hg pt
  rcases le_total (t+s) (B*t) with len|large
  · have e := shadowBound hf p g hk he ha iu uj hs pt horiz (by linarith) bound.1 hg cap len slope
    linarith only [e,dir,pay,loss,pos,mul_le_mul_of_nonneg_right ga hs,
      mul_le_mul_of_nonneg_right gr hz,mul_nonneg hg.le hz,mul_le_mul_of_nonneg_left ts hg.le]
  · have far : t ≤ γ*s := by
      unfold B at large; rw [add_mul,one_mul,div_mul_eq_mul_div] at large
      linarith [(div_le_iff₀ hg).mp (show 1*t/γ ≤ s by linarith)]
    have e₁ := up (X u+s) (Y u+t) (by linarith) (by linarith) (by linarith)
    have e₂ := up (X u) (Y u+t+s) le_rfl (by linarith) (by linarith)
    unfold W excess at bound; unfold error
    linarith only [e₁,e₂,eq,bound.2,dir,pay,loss,pos,far,mul_le_mul_of_nonneg_right ga hs,
      mul_le_mul_of_nonneg_right gr hz,mul_nonneg hg.le hz,mul_le_mul_of_nonneg_left ts hg.le]

#print axioms corner
end
end ObjectiveTransport.Triple.CPZProof
