import Pure.ObjectiveBranchPath

/-! CPZ, horizontal case. Keep the grid exactly horizontal at Y j. A nearby
point of the good chain lies southwest of each grid point, so the boundary
error pays for moving to the grid while the direction sum telescopes exactly. -/
namespace ObjectiveTransport.Triple.CPZProof
open Set Finset
noncomputable section
variable {f : Profile} {a b c Q i j κ ε : ℝ} {X Y : ℝ → ℝ}

private theorem grid (hf : Branch f) {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (lt : x < u)
    (room : u+y ≤ 1) (n : ℕ) (hn : 0 < (n:ℝ)) :
    ∃ v t : ℝ, 0 < t ∧ (n:ℝ)*t = u-x ∧ x ≤ v ∧ v+t ≤ u ∧ -t ≤ (n:ℝ)*initial f t v y := by
  let t := (u-x)/n
  let z (m : ℕ) := x+m*t
  let d (m : ℕ) := dir f (z m) y (y+t)
  have ht : 0 < t := div_pos (by linarith) hn
  have nt : (n:ℝ)*t = u-x := mul_div_cancel₀ _ hn.ne'
  have zero : z 0=x := by simp [z]
  have last : z n=u := by unfold z; rw [nt]; ring
  have mono : Monotone z := by intro k m h; unfold z; gcongr
  have step (k : ℕ) : z (k+1) = z k+t := by simp [z]; ring
  have hgt : 0 < n := by exact_mod_cast hn
  have yt : y+t ≤ 1 := by have h := mono (show 0+1 ≤ n from hgt); rw [step,last,zero] at h; linarith
  have start : d 0 ≤ t := by
    unfold d; rw [zero]; exact (dir_bounds hf hx hy (by linarith : y ≤ y+t) (by linarith) yt).2.trans (by linarith)
  have finish : 0 ≤ d n := by
    unfold d; rw [last]; exact (dir_bounds hf (hx.trans lt.le) hy (by linarith) room yt).1
  obtain ⟨k,mem,h⟩ := exists_min_image (range n) (fun k => d k-d (k+1)) (nonempty_range_iff.mpr hgt.ne')
  have lim := sum_le_sum (s := range n) h
  rw [sum_range_sub',sum_const,card_range,nsmul_eq_mul] at lim
  have lu := mono (show k+1 ≤ n from mem_range.mp mem); rw [step,last] at lu
  have xl := mono (Nat.zero_le k); rw [zero] at xl
  have inc : d (k+1) - d k ≤ initial f t (z k) y := by
    unfold d; rw [step]; exact initial_dir hf (hx.trans xl) hy ht.le (by linarith)
  exact ⟨z k,t,ht,nt,xl,lu,by linarith only [lim,start,finish,mul_le_mul_of_nonneg_left inc hn.le]⟩

private theorem cost (hf : Branch f) (p : Path f a b c Q X Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u x y s : ℝ} (hu : u ∈ Icc 0 Q) (xu : X u ≤ x) (yu : Y u ≤ y) (hs : 0 ≤ s)
    (lim : s ≤ 1-x-y) : (a+b-3)*s/2 - 2*((x-X u)+(y-Y u)) ≤ error f s x y := by
  obtain ⟨xx,yy,_,face_eq,up⟩ := p.point _ hu
  have h := (face_step hf xx yy xu yu (by linarith)).2
  have l := up (x+s) y (by linarith) yu (by linarith)
  have r := up x (y+s) xu (by linarith) (by linarith)
  unfold error
  linarith only [h,l,r,face_eq,mul_le_mul_of_nonneg_left xu ha,mul_le_mul_of_nonneg_left yu hb]

private theorem slack {n S δ t x y : ℝ} (hn : 0 < n) (hk : 0 < κ) (hs : 0 < S)
    (hd : δ ≤ 1/(2*n^2*(1+2/κ))) (he : ε ≤ δ) (len : S ≤ 2*(n*t))
    (hx : κ*x ≤ 2*ε*S) (hy : y ≤ δ*S) : n*(x+y) ≤ t := by
  have h : x ≤ (2/κ)*(δ*S) := by
    apply le_of_mul_le_mul_left _ hk
    rw [← mul_assoc,mul_div_cancel₀ _ hk.ne']; linarith only [hx,mul_le_mul_of_nonneg_right he hs.le]
  have z := (le_div_iff₀ (by positivity)).mp hd
  have q := mul_le_mul_of_nonneg_right z hs.le
  apply le_of_mul_le_mul_left _ hn
  linarith only [len,q,mul_le_mul_of_nonneg_left (add_le_add h hy) (sq_nonneg n)]

theorem horizontal {ρ : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (gap : 3 < a+b) (hk : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {f : Profile} {c Q i j ε : ℝ} {X Y : ℝ → ℝ},
      Branch f → Path f a b c Q X Y → Flat f X Y Q i j κ ε → 0 < ε → ε ≤ δ →
      Y j-Y i ≤ δ*span X Y i j → Effective f c ρ := by
  have gp : 0 < a+b-3 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max (6/(a+b-3)) (6/ρ))
  obtain ⟨hn,hnρ⟩ := max_lt_iff.mp hn
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have ng : 6 < (n:ℝ)*(a+b-3) := (div_lt_iff₀ gp).mp hn
  let δ := min (1/2:ℝ) (1/(2*(n:ℝ)^2*(1+2/κ)))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro f c Q i j ε X Y hf p g he le dy
  have mi : i ∈ Icc 0 Q := ⟨g.start,g.pos.le.trans g.stop⟩
  have mj : j ∈ Icc 0 Q := ⟨g.start.trans g.pos.le,g.stop⟩
  have xi := (p.point _ mi).1
  obtain ⟨_,yj,lim,_⟩ := p.point _ mj
  obtain ⟨room,small⟩ := lt_min_iff.mp lim
  have half := mul_le_mul_of_nonneg_right (show δ ≤ 1/2 from min_le_left _ _) g.length.le
  have h : span X Y i j ≤ 2*(X j-X i) := by unfold span at *; linarith only [half,dy]
  have dx : X i < X j := by linarith only [g.length,h]
  obtain ⟨v,t,ht,nt,xv,vt,inc⟩ := grid hf xi yj dx (by linarith) n np
  obtain ⟨u,hu,xu,close⟩ := approxX p g hk he xv (by linarith)
  have mu : u ∈ Icc 0 Q := ⟨g.start.trans hu.1,hu.2.trans g.stop⟩
  have yu := p.my mu mj hu.2
  have smallErr := slack np hk g.length (show δ ≤ _ from min_le_right _ _) le
    (h.trans_eq (by rw [nt])) close (show Y j-Y u ≤ δ*span X Y i j by linarith only [dy,p.my mi mu hu.1])
  refine ⟨v,Y j,t,xi.trans xv,yj,ht,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro s h hs hh ts lim
  have err := cost hf p ha hb mu xu yu hs lim
  apply pos_of_mul_pos_right _ np.le
  have first : 6*t < (n:ℝ)*(a+b-3)*s + n*ρ*h := by
    have hnρ := (div_lt_iff₀ hρ).mp hnρ
    linarith only [ht,ts,
      mul_le_mul_of_nonneg_right ng.le hs,mul_le_mul_of_nonneg_right hnρ.le hh,
      mul_lt_mul_of_pos_right (lt_min ng hnρ) ht,
      mul_le_mul_of_nonneg_left ts (by positivity : 0 ≤ min ((n:ℝ)*(a+b-3)) ((n:ℝ)*ρ)),
      mul_le_mul_of_nonneg_right (min_le_left ((n:ℝ)*(a+b-3)) ((n:ℝ)*ρ)) hs,
      mul_le_mul_of_nonneg_right (min_le_right ((n:ℝ)*(a+b-3)) ((n:ℝ)*ρ)) hh]
  linarith only [first,inc,smallErr,mul_le_mul_of_nonneg_left err np.le,mul_nonneg (mul_nonneg np.le hρ.le) hh]

#print axioms horizontal
end
end ObjectiveTransport.Triple.CPZProof
