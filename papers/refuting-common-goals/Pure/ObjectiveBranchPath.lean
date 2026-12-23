import Pure.ObjectiveBranch

namespace ObjectiveTransport.Triple.CPZProof
open Set
noncomputable section

def flip (f : Profile) : Profile := fun x y z => f y x z

def dir (f : Profile) (x y z : ℝ) := f x z (x+y) - face f x y

structure Path (f : Profile) (a b c Q : ℝ) (X Y : ℝ → ℝ) : Prop where
  pos : 0 < Q
  mx : MonotoneOn X (Icc 0 Q)
  my : MonotoneOn Y (Icc 0 Q)
  point : ∀ q ∈ Icc 0 Q, 0 ≤ X q ∧ 0 ≤ Y q ∧ X q + Y q < min c (1/4) ∧
    face f (X q) (Y q) - a*X q - b*Y q = q ∧
    ∀ x y : ℝ, X q ≤ x → Y q ≤ y → x+y ≤ 1 → q ≤ face f x y - a*x - b*y

def span (X Y : ℝ → ℝ) (i j : ℝ) := (X j-X i)+(Y j-Y i)

def content (f : Profile) (X Y : ℝ → ℝ) (i j : ℝ) := dir f (X i) (Y i) (Y j)

structure Flat (f : Profile) (X Y : ℝ → ℝ) (Q i j κ ε : ℝ) : Prop where
  start : 0 ≤ i
  stop : j ≤ Q
  pos : i < j
  length : 0 < span X Y i j
  dense : ∀ u v : ℝ, i ≤ u → u ≤ v → v ≤ j →
    κ * span X Y u v ≤ (v-u) + ε * span X Y i j
  slope : ∀ u v : ℝ, i ≤ u → u ≤ v → v ≤ j → Y v-Y u ≤ X v-X u + ε * span X Y i j
  loss : ∀ u v : ℝ, i ≤ u → u ≤ v → v ≤ j → content f X Y u j ≤
    content f X Y u v + content f X Y v j + ε * span X Y i j

variable {f : Profile} {a b c Q i j k κ ε : ℝ} {X Y : ℝ → ℝ}

theorem D.flip {x y z : ℝ} (h : D x y z) : D y x z :=
  ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,by rw [add_comm]; exact h.2.2.2.2.2.2⟩

theorem Branch.flip (hf : Branch f) : Branch (CPZProof.flip f) where
  zero := hf.zero
  step h h' x y z := by
    have := hf.step h.flip h'.flip y x z
    rw [add_comm (_-_) (_-_)] at this; exact this
  submod h h' hm := hf.submod h.flip h'.flip hm.flip

@[simp] theorem face_flip (f : Profile) (x y : ℝ) : face (flip f) x y = face f y x := by
  unfold face flip; rw [add_comm]

theorem Path.flip (p : Path f a b c Q X Y) : Path (CPZProof.flip f) b a c Q Y X := by
  refine ⟨p.pos,p.my,p.mx,fun q h => ?_⟩
  obtain ⟨hx,hy,sz,eq,good⟩ := p.point q h
  refine ⟨hy,hx,by rwa [add_comm],?_,fun x y ay ax s => ?_⟩
  · rw [face_flip]; linarith
  · rw [face_flip]; linarith [good y x ax ay (by linarith)]

theorem face_step (hf : Branch f) {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x ≤ u) (hyv : y ≤ v) (huv : u+v ≤ 1) :
    0 ≤ face f u v - face f x y ∧ face f u v - face f x y ≤ 2*((u-x)+(v-y)) := by
  have h := hf.step (z := x+y) (Z := u+v) (by unfold D; constructor <;> grind)
    (by unfold D; grind) hxu hyv (by linarith)
  unfold face; exact ⟨h.1,by linarith [h.2]⟩

theorem dir_bounds (hf : Branch f) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z)
    (h : x+y ≤ 1) (hz : z ≤ 1) : 0 ≤ dir f x y z ∧ dir f x y z ≤ z-y := by
  have v := hf.step (z := x+y) (Z := x+y) (by unfold D; grind) (by unfold D; grind)
    (le_refl x) hyz le_rfl
  simpa [dir,face] using v

theorem initial_dir (hf : Branch f) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : x+y+t ≤ 1) : dir f (x+t) y (y+t) - dir f x y (y+t) ≤ initial f t x y := by
  have v := hf.step (z := x+y) (Z := x+(y+t)) (by unfold D; grind) (by unfold D; grind)
    (le_refl x) (le_refl (y+t)) (by linarith)
  unfold dir initial face
  rw [show x+t+y=x+y+t by ring]; linarith [v.2]

theorem content_bounds (hf : Branch f) (p : Path f a b c Q X Y) (hi : 0 ≤ i)
    (hij : i ≤ j) (hj : j ≤ Q) : 0 ≤ content f X Y i j ∧ content f X Y i j ≤ Y j-Y i := by
  have mi : i ∈ Icc 0 Q := ⟨hi,hij.trans hj⟩
  have mj : j ∈ Icc 0 Q := ⟨hi.trans hij,hj⟩
  obtain ⟨x,y,l,_⟩ := p.point _ mi
  obtain ⟨x',y',l',_⟩ := p.point _ mj
  exact dir_bounds hf x y (p.my mi mj hij) (by linarith [(lt_min_iff.mp l).2])
    (by linarith [(lt_min_iff.mp l').2])

/-- Submodularity bounds a partial direction drop by the deficit of a
single split of a chain interval. -/
theorem dir_split (hf : Branch f) {x y u v z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xu : x ≤ u) (yv : y ≤ v) (vz : v ≤ z) (room : u+v ≤ 1) (hz : z ≤ 1) :
    dir f x y v + dir f u v z ≤ dir f x y z := by
  have h := hf.submod (x := x) (y := z) (z := x+y) (X := u) (Y := v) (Z := u+v)
    (by unfold D; grind) (by unfold D; grind) (by unfold D; grind)
  rw [max_eq_right xu,max_eq_left vz,max_eq_right (add_le_add xu yv),
    min_eq_left xu,min_eq_right vz,min_eq_left (add_le_add xu yv)] at h
  unfold dir face; linarith

theorem content_add (hf : Branch f) (p : Path f a b c Q X Y) (hi : 0 ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ Q) :
    content f X Y i j + content f X Y j k ≤ content f X Y i k := by
  have mi : i ∈ Icc 0 Q := ⟨hi,by linarith⟩
  have mj : j ∈ Icc 0 Q := ⟨by linarith,by linarith⟩
  have mk : k ∈ Icc 0 Q := ⟨by linarith,hk⟩
  obtain ⟨x,y,_,_⟩ := p.point _ mi
  obtain ⟨_,_,l,_⟩ := p.point _ mj
  obtain ⟨x',_,l',_⟩ := p.point _ mk
  exact dir_split hf x y (p.mx mi mj hij) (p.my mi mj hij) (p.my mj mk hjk)
    (by linarith [(lt_min_iff.mp l).2]) (by linarith [(lt_min_iff.mp l').2])

/-- A small additive density defect controls every jump even if the
parameterization has discontinuities. -/
theorem approxCoord (g : Flat f X Y Q i j κ ε) (hk : 0 < κ) (he : 0 < ε)
    (Z : ℝ → ℝ) (hd : ∀ u v, i ≤ u → u ≤ v → v ≤ j → Z v-Z u ≤ span X Y u v)
    {x : ℝ} (lo : Z i ≤ x) (hi : x ≤ Z j) :
    ∃ u ∈ Icc i j, Z u ≤ x ∧ κ*(x-Z u) ≤ 2*ε*span X Y i j := by
  let L := ε * span X Y i j
  have l : 0 < L := mul_pos he g.length
  let S := {u | u ∈ Icc i j ∧ Z u ≤ x}
  have ne : S.Nonempty := ⟨i,⟨le_rfl,g.pos.le⟩,lo⟩
  have ub : sSup S ≤ j := csSup_le ne fun _ h => h.1.2
  obtain ⟨u,hu,near⟩ := exists_lt_of_lt_csSup ne (show sSup S-L/2 < sSup S by linarith)
  have U := le_csSup (show BddAbove S from ⟨j,fun _ h => h.1.2⟩) hu
  let v := min j (sSup S+L/2)
  have V : u ≤ v := le_min hu.1.2 (by linarith)
  have h : x ≤ Z v := by
    rcases le_total j (sSup S+L/2) with h|h
    · simpa [v,min_eq_left h] using hi
    by_contra! lt
    have mem : v ∈ S := ⟨⟨hu.1.1.trans V,min_le_left _ _⟩,lt.le⟩
    have vv := le_csSup (show BddAbove S from ⟨j,fun _ w => w.1.2⟩) mem
    rw [show v = sSup S+L/2 from min_eq_right h] at vv; linarith
  refine ⟨u,hu.1,hu.2,?_⟩
  have vv : v ≤ sSup S+L/2 := min_le_right _ _
  have le : x-Z u ≤ span X Y u v := (sub_le_sub_right h _).trans (hd u v hu.1.1 V (min_le_left _ _))
  have est := (mul_le_mul_of_nonneg_left le hk.le).trans (g.dense u v hu.1.1 V (min_le_left _ _))
  unfold L at near vv; linarith

theorem approxX (p : Path f a b c Q X Y) (g : Flat f X Y Q i j κ ε) (hk : 0 < κ)
    (he : 0 < ε) {x : ℝ} (lo : X i ≤ x) (hi : x ≤ X j) :
    ∃ u ∈ Icc i j, X u ≤ x ∧ κ*(x-X u) ≤ 2*ε*span X Y i j := by
  refine approxCoord g hk he X (fun u v l m r => ?_) lo hi
  exact le_add_of_nonneg_right (sub_nonneg.mpr (p.my ⟨g.start.trans l,by linarith [g.stop]⟩
    ⟨by linarith [g.start],r.trans g.stop⟩ m))

theorem approxY (p : Path f a b c Q X Y) (g : Flat f X Y Q i j κ ε) (hk : 0 < κ)
    (he : 0 < ε) {y : ℝ} (lo : Y i ≤ y) (hi : y ≤ Y j) :
    ∃ u ∈ Icc i j, Y u ≤ y ∧ κ*(y-Y u) ≤ 2*ε*span X Y i j := by
  refine approxCoord g hk he Y (fun u v l m r => ?_) lo hi
  exact le_add_of_nonneg_left (sub_nonneg.mpr (p.mx ⟨g.start.trans l,by linarith [g.stop]⟩
    ⟨by linarith [g.start],r.trans g.stop⟩ m))

end
end ObjectiveTransport.Triple.CPZProof
