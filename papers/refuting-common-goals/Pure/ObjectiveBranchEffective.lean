import Pure.ObjectiveBranchChain
import Pure.ObjectiveBranchFlat
import Pure.ObjectiveBranchHorizontal
import Pure.ObjectiveBranchCorner

/-! CPZ Theorem 5.1 directly from the limit inequalities. The chain
interval selection and corner stopping argument avoid a differentiability
or density theorem, microscopic limits and logarithmic averaging. -/
namespace ObjectiveTransport.Triple.CPZProof
noncomputable section
variable {f : Profile} {a b c κ ρ : ℝ}

theorem oriented (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (gap : 3 < a+b) (hk : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : Profile} {c Q i j ε : ℝ} {X Y : ℝ → ℝ},
      Branch f → Path f a b c Q X Y → Flat f X Y Q i j κ ε → 0 < ε → ε ≤ η → Effective f c ρ := by
  obtain ⟨δ,hd,h⟩ := horizontal hρ ha hb gap hk
  obtain ⟨η,he,v⟩ := corner hρ ha hb gap hk hd
  refine ⟨min δ η,lt_min hd he,?_⟩
  intro f c Q i j ε X Y hf hp g pe le
  rcases le_total (Y j-Y i) (δ*span X Y i j) with l|r
  · exact h hf hp g pe (le_min_iff.mp le).1 l
  · exact v hf hp g pe (le_min_iff.mp le).2 r

theorem unflip (h : Effective (flip f) c ρ) : Effective f c ρ := by
  obtain ⟨x,y,t,hx,hy,ht,xc,yc,tc,room,e⟩ := h
  refine ⟨y,x,t,hy,hx,ht,yc,xc,tc,by linarith,fun s z hs hz l u => ?_⟩
  have h := e s z hs hz l (by linarith)
  simp only [initial,error,face_flip] at h
  unfold flip at h
  unfold initial error
  rw [add_comm y x]; linarith only [h]

theorem effective {f : Profile} (hf : Branch f) {α β : ℝ} (gap : 3 < α+β)
    (growth : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → α*x+β*y ≤ face f x y)
    {c : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : Effective f c ρ := by
  have axis : face f 0 0 = 0 := by simp [face,hf.zero]
  have A : α ≤ 2 := by linarith [growth 1 0 zero_le_one le_rfl (by norm_num),
    (face_step hf (x:=0) (y:=0) le_rfl le_rfl zero_le_one le_rfl (by norm_num)).2]
  have B : β ≤ 2 := by linarith [growth 0 1 le_rfl zero_le_one (by norm_num),
    (face_step hf (x:=0) (y:=0) le_rfl le_rfl le_rfl zero_le_one (by norm_num)).2]
  let r := (α+β-3)/4
  let a := α-r
  let b := β-r
  have hr : 0 < r := by unfold r; linarith
  have ha : 0 ≤ a := by unfold a r; linarith
  have hb : 0 ≤ b := by unfold b r; linarith
  have sum : 3 < a+b := by unfold a b r; linarith
  obtain ⟨Q,pos,X,Y,mx,my,p⟩ := chain hf (a:=a) (b:=b) hr hc (by
    simpa [a,b] using growth)
  have hp : Path f a b c Q X Y := ⟨pos,mx,my,p⟩
  obtain ⟨κ,hk,find⟩ := flat hf hp ha hb
  obtain ⟨u,pu,left⟩ := oriented hρ ha hb sum hk
  obtain ⟨v,pv,right⟩ := oriented hρ hb ha (by linarith) hk
  have pe := lt_min pu pv
  obtain ⟨i,j,g|g⟩ := find _ pe
  · exact left hf hp g pe (min_le_left _ _)
  · exact unflip (right hf.flip hp.flip g pe (min_le_right _ _))

#print axioms effective
end
end ObjectiveTransport.Triple.CPZProof
