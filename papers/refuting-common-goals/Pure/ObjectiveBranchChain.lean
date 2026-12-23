import Pure.ObjectiveBranch

/-! CPZ §6.1. A simultaneous monotone choice at *every* level follows from
compactness of the product of squares. Upward goodness is closed because
it can be tested at coordinatewise maxima with fixed points of the square. -/
namespace ObjectiveTransport.Triple.CPZProof
open Set Topology Filter
noncomputable section
namespace Selection
private abbrev Pt := ℝ × ℝ
private def box (d : ℝ) := Icc ((0,0) : Pt) (d,d)
private def join (z w : Pt) : Pt := (max z.1 w.1,max z.2 w.2)
private def clip (d x : ℝ) := min (max x 0) d
private def record (F : Pt → ℝ) (d q : ℝ) (z : Pt) : Prop :=
  F z = q ∧ ∀ w : ↥(box d), q ≤ F (join z w)

variable {f : Profile} {d Q : ℝ} {F : Pt → ℝ}

private theorem cont (hf : Branch f) (hd : 0 < d) (u : d ≤ 1/4) :
    Continuous (fun z : Pt => face f (clip d z.1) (clip d z.2)) := by
  let x (z : Pt) := clip d z.1
  let y (z : Pt) := clip d z.2
  have cx : Continuous x := (continuous_fst.max continuous_const).min continuous_const
  have cy : Continuous y := (continuous_snd.max continuous_const).min continuous_const
  have m (t) : clip d t ∈ Icc 0 d := ⟨le_min (le_max_right _ _) hd.le,min_le_right _ _⟩
  apply hf.face_continuousOn.comp_continuous (cx.prodMk cy)
  intro z
  have a : x z ∈ Icc 0 d := m _; have b : y z ∈ Icc 0 d := m _
  exact ⟨a.1,b.1,show x z+y z ≤ 1 by linarith [a.2,b.2]⟩

private theorem extend (hc : Continuous F) (hi : ∀ y ∈ Icc 0 d, Q < F (d,y))
    {q : ℝ} (hq : q ≤ Q) {z : Pt} (hz : z ∈ box d) (h : F z ≤ q) :
    ∃ w ∈ box d, z ≤ w ∧ record F d q w := by
  let R := Icc z (d,d) ∩ {x | F x ≤ q}
  have cp : IsCompact R := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have ne : z ∈ R := ⟨⟨le_rfl,hz.2⟩,h⟩
  obtain ⟨w,hw,mx⟩ := cp.exists_isMaxOn ⟨z,ne⟩ (continuous_fst.add continuous_snd).continuousOn
  have m : w ∈ box d := ⟨hz.1.trans hw.1.1,hw.1.2⟩
  have e : F w = q := by
    obtain ⟨x,⟨l,r⟩,eq⟩ := intermediate_value_Icc m.2.1
      (hc.comp (continuous_id.prodMk (continuous_const (y := w.2)))).continuousOn
      (show q ∈ Icc (F w) (F (d,w.2)) from ⟨hw.2,hq.trans (hi w.2 ⟨m.1.2,m.2.2⟩).le⟩)
    change F (x,w.2) = q at eq
    have t : (x,w.2) ∈ R := ⟨⟨⟨hw.1.1.1.trans l,hw.1.1.2⟩,r,m.2.2⟩,eq.le⟩
    have a : x + w.2 ≤ w.1 + w.2 := mx t
    rwa [show x = w.1 by linarith] at eq
  refine ⟨w,m,hw.1.1,e,fun v => ?_⟩
  by_contra! no
  have le : w ≤ join w v := ⟨le_max_left _ _,le_max_left _ _⟩
  have t : join w v ∈ R := ⟨⟨hw.1.1.trans le,max_le m.2.1 v.property.2.1,
    max_le m.2.2 v.property.2.2⟩,no.le⟩
  have a : (join w v).1 + (join w v).2 ≤ w.1+w.2 := mx t
  have eq : join w v = w := Prod.ext (by linarith [le.1,le.2]) (by linarith [le.1,le.2])
  rw [eq,e] at no; exact lt_irrefl _ no

private theorem simultaneous (hc : Continuous F) (hd : 0 < d) (base : F (0,0) = 0)
    (hi : ∀ y ∈ Icc 0 d, Q < F (d,y)) :
    ∃ v : ℝ → Pt, Monotone v ∧ ∀ q ∈ Icc 0 Q, v q ∈ box d ∧ record F d q (v q) := by
  let S : Set (ℝ → Pt) := {v | ∀ q, v q ∈ box d} ∩ {v | Monotone v}
  have cp : IsCompact S := (isCompact_pi_infinite (fun _ : ℝ => (isCompact_Icc : IsCompact (box d)))).inter_right isClosed_monotone
  let U (q : ↥(Icc 0 Q)) : Set (ℝ → Pt) := {v | record F d q (v q)}
  have cl (q) : IsClosed (U q) := by
    unfold U record; rw [ofPred_and,ofPred_forall]
    refine (isClosed_eq (hc.comp (continuous_apply _)) continuous_const).inter (isClosed_iInter fun w => ?_)
    exact isClosed_le continuous_const (hc.comp (((continuous_apply _).fst.max continuous_const).prodMk
      ((continuous_apply _).snd.max continuous_const)))
  have finite (s : Finset (Icc 0 Q)) : ∃ v ∈ S, (∀ q ∈ s, v ∈ U q) ∧ ∀ x : ℝ, 0 ≤ x → F (v x) ≤ x := by
    induction s using Finset.induction_on_max with
    | empty =>
      exact ⟨fun _ => (0,0),⟨fun _ => ⟨le_rfl,hd.le,hd.le⟩,monotone_const⟩,
        fun q h => (Finset.notMem_empty q h).elim,fun x hx => base.le.trans hx⟩
    | insert q s top ih =>
      obtain ⟨v,⟨inbox,mono⟩,ok,below⟩ := ih
      change Monotone v at mono
      obtain ⟨z,hz,vz,good⟩ := extend hc hi q.property.2 (inbox q) (below q q.property.1)
      let w (x : ℝ) := if x < q then v x else z
      refine ⟨w,⟨fun x => ?_,show Monotone w from ?_⟩,?_,?_⟩
      · unfold w; split; exact inbox _; exact hz
      · intro x y le; unfold w; split_ifs with a b b
        · exact mono le
        · exact (mono a.le).trans vz
        · exact (a (le.trans_lt b)).elim
        · exact le_rfl
      · intro p hp; change record F d p (w p); unfold w
        rcases Finset.mem_insert.mp hp with rfl|m
        · rw [if_neg (lt_irrefl _)]; exact good
        · rw [if_pos (show (p:ℝ) < q from top p m)]; exact ok _ m
      · intro x hx; unfold w; split
        · exact below _ hx
        · rename_i l; exact good.1.le.trans (le_of_not_gt l)
  obtain ⟨v,⟨inbox,mono⟩,all⟩ := cp.inter_iInter_nonempty U cl (fun s => by
    obtain ⟨v,hv,h,_⟩ := finite s
    exact ⟨v,hv,mem_iInter₂.mpr h⟩)
  exact ⟨v,mono,fun q hq => ⟨inbox _,mem_iInter.mp all ⟨q,hq⟩⟩⟩

end Selection
open Selection

theorem chain {f : Profile} (hf : Branch f) {a b r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (grow : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → (a+r)*x+(b+r)*y ≤ face f x y) :
    ∃ Q : ℝ, 0 < Q ∧ ∃ X Y : ℝ → ℝ, MonotoneOn X (Icc 0 Q) ∧ MonotoneOn Y (Icc 0 Q) ∧
      ∀ q ∈ Icc 0 Q, 0 ≤ X q ∧ 0 ≤ Y q ∧ X q + Y q < min c (1/4) ∧
        face f (X q) (Y q) - a*X q - b*Y q = q ∧
        ∀ x y : ℝ, X q ≤ x → Y q ≤ y → x+y ≤ 1 → q ≤ face f x y - a*x - b*y := by
  let d := min c (1/4) / 2
  have hd : 0 < d := half_pos (lt_min hc (by norm_num))
  have du : d ≤ 1/4 := by unfold d; linarith [min_le_right c (1/4:ℝ)]
  let Q := r*d/2
  let F (z : Pt) := face f (clip d z.1) (clip d z.2) - a*z.1 - b*z.2
  have contF : Continuous F := ((cont hf hd du).sub (continuous_const.mul continuous_fst)).sub
    (continuous_const.mul continuous_snd)
  have val {x y : ℝ} (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) :
      F (x,y) = face f x y - a*x - b*y := by
    simp only [F,clip,max_eq_left hx.1,max_eq_left hy.1,min_eq_left hx.2,min_eq_left hy.2]
  have base : F (0,0) = 0 := by rw [val ⟨le_rfl,hd.le⟩ ⟨le_rfl,hd.le⟩]; simp [face,hf.zero]
  have high (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (s : x+y ≤ 1) (l : d ≤ x+y) :
      Q < face f x y - a*x - b*y := by
    unfold Q; linarith only [grow x y hx hy s,mul_le_mul_of_nonneg_left l hr.le,mul_pos hr hd]
  have edge (y : ℝ) (hy : y ∈ Icc 0 d) : Q < F (d,y) := by
    rw [val ⟨hd.le,le_rfl⟩ hy]; exact high d y hd.le hy.1 (by linarith [hy.2]) (by linarith [hy.1])
  obtain ⟨v,hv,ok⟩ := simultaneous contF hd base edge
  refine ⟨Q,half_pos (mul_pos hr hd),fun q => (v q).1,fun q => (v q).2,
    fun _ _ _ _ h => (hv h).1,fun _ _ _ _ h => (hv h).2,?_⟩
  intro q hq; dsimp only
  obtain ⟨m,e,l⟩ := ok q hq
  have hx : (v q).1 ∈ Icc 0 d := ⟨m.1.1,m.2.1⟩
  have hy : (v q).2 ∈ Icc 0 d := ⟨m.1.2,m.2.2⟩
  have same := (val hx hy).symm.trans e
  have small : (v q).1 + (v q).2 < d := by
    by_contra! large
    exact (high _ _ hx.1 hy.1 (by linarith [hx.2,hy.2]) large).not_ge (same.le.trans hq.2)
  refine ⟨hx.1,hy.1,by dsimp [d] at small hd; linarith,same,?_⟩
  intro x y lx ly s
  have x0 := hx.1.trans lx; have y0 := hy.1.trans ly
  by_cases large : d ≤ x+y
  · exact hq.2.trans (high x y x0 y0 s large).le
  have xd : x ≤ d := by linarith
  have yd : y ≤ d := by linarith
  have w := l ⟨(x,y),⟨x0,y0⟩,xd,yd⟩
  simpa only [Selection.join,max_eq_right lx,max_eq_right ly,val ⟨x0,xd⟩ ⟨y0,yd⟩] using w

#print axioms chain
end
end ObjectiveTransport.Triple.CPZProof
