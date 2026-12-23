import Pure.ObjectiveTriple

/-! Complete an isolated Cartesian grid to a finite panel by adding axis
strips in its gaps. Every row has the same live answer. -/
namespace ObjectiveTransport.Triple
open Finset
noncomputable section
variable {S T : Finset ℝ} {e : ℝ} {p u : Point}

def law (p u : Point) : Law := (1/2+(u.1-dot u p)/4,1/2+(u.2-dot u p)/4,1/2-dot u p/4)

theorem law_valid (hp : p ∈ simplex) (a : |u.1| ≤ 1) (b : |u.2| ≤ 1) : law p u ∈ cube := by
  obtain ⟨l,r,s⟩ := hp
  have t : |dot u p| ≤ 1 := by
    apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg r]
    exact (add_le_add (mul_le_of_le_one_left l a) (mul_le_of_le_one_left r b)).trans s
  obtain ⟨a₁,a₂⟩ := abs_le.mp a; obtain ⟨b₁,b₂⟩ := abs_le.mp b; obtain ⟨c,d⟩ := abs_le.mp t
  simp only [law,cube,Margin.square,Set.mem_prod,Set.mem_Icc]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem strip (he : 0 < e) (se : e ≤ 1/4) (hp : p ∈ simplex) (a : |u.1| ≤ 1) (b : |u.2| ≤ 1) :
    ∃ w : Row, w.y = 1/2-2*e ∧ w.away (2*e) p ∧ ∀ q, 8*e ≤ |dot u (q-p)| → w.fits q := by
  let w : Row := ⟨law p u,law p (-u),1/2-2*e,law_valid hp a b,
    law_valid hp (by simpa using a) (by simpa using b),by constructor <;> linarith⟩
  have l (q : Point) : pred w.a q = 1/2+dot u (q-p)/4 := by simp [w,pred,law,dot]; ring
  have r (q : Point) : pred w.b q = 1/2-dot u (q-p)/4 := by simp [w,pred,law,dot]; ring
  refine ⟨w,rfl,fun z hz => ?_,fun q h => ?_⟩
  · have h : pred z p ∈ (fun z => pred z p) '' w.laws := ⟨z,hz,rfl⟩
    rw [w.image,l,r] at h; simp [dot] at h
    apply le_trans _ (le_abs_self _); change _ ≤ pred z p-(1/2-2*e); linarith
  · rw [w.exact,l,r]; change min _ _ ≤ 1/2-2*e ∧ 1/2-2*e ≤ max _ _
    rcases le_abs.mp h with t|t
    · exact ⟨min_le_of_right_le (by linarith),le_max_of_le_left (by linarith)⟩
    · exact ⟨min_le_of_left_le (by linarith),le_max_of_le_right (by linarith)⟩

theorem guard (he : 0 < e) (se : e ≤ 1/4) (h : Grid S T (24*e)) (hp : p ∈ simplex) :
    ∃ w : Row, w.y = 1/2-2*e ∧ w.away (2*e) p ∧
      ∀ i ∈ S ×ˢ T, ∀ j ∈ S ×ˢ T, ¬ w.fits i → ¬ w.fits j → i = j := by
  by_cases x : ∃ a ∈ S, |a-p.1| ≤ 8*e
  · obtain ⟨a,ha,ax⟩ := x
    by_cases y : ∃ b ∈ T, |b-p.2| ≤ 8*e
    · obtain ⟨b,hb,by'⟩ := y
      let k := (a,b)
      obtain ⟨u,ua,ub,sep⟩ := h.2 k (mem_product.mpr ⟨ha,hb⟩)
      obtain ⟨w,v,m,ok⟩ := strip he se hp ua ub
      have near : |dot u (k-p)| ≤ 16*e := by
        apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul]
        exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ua).trans ax)
          ((mul_le_of_le_one_left (abs_nonneg _) ub).trans by')).trans (by linarith)
      have unique (i) (hi : i ∈ S ×ˢ T) (bad : ¬ w.fits i) : k = i := by
        by_contra ne; apply bad; apply ok
        have eq : dot u (i-k) = dot u (i-p)-dot u (k-p) := by simp [dot]; ring
        have l := sep i hi ne; rw [eq] at l
        linarith [abs_sub (dot u (i-p)) (dot u (k-p))]
      exact ⟨w,v,m,fun i hi j hj mi mj => (unique i hi mi).symm.trans (unique j hj mj)⟩
    · push Not at y
      obtain ⟨w,v,m,ok⟩ := strip he se hp (u := (0,1)) (by norm_num) (by norm_num)
      exact ⟨w,v,m,fun i hi _ _ mi => (mi (ok i (by simpa [dot] using
        (y i.2 (mem_product.mp hi).2).le))).elim⟩
  · push Not at x
    obtain ⟨w,v,m,ok⟩ := strip he se hp (u := (1,0)) (by norm_num) (by norm_num)
    exact ⟨w,v,m,fun i hi _ _ mi => (mi (ok i (by simpa [dot] using
      (x i.1 (mem_product.mp hi).1).le))).elim⟩

theorem grid_panel (he : 0 < e) (se : e ≤ 1/4) (h : Grid S T (24*e)) :
    ∃ (X : Type) (_ : Fintype X) (f : X → Row), (∀ i, (f i).y = 1/2-2*e) ∧ MarginAt f e ∧
      ∀ I : Finset X, I.card < S.card*T.card → FitsPanel f I := by
  classical
  let n := ⌊8/e⌋₊ + 1
  have large : 8/e < (n:ℝ) := by unfold n; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨M,_,valid,cover⟩ := mesh he ((div_lt_iff₀ he).mp large).le
  choose f y peak one using fun p : ↥M => guard he se h (valid _ p.property)
  refine ⟨↥M,inferInstance,f,y,fun q hq => ?_,fun I sm => ?_⟩
  · obtain ⟨p,hp,near⟩ := cover q hq
    exact ⟨⟨p,hp⟩,fun z hz => le_trans (by linarith) (Row.move (peak ⟨p,hp⟩) near z hz)⟩
  · by_contra! bad
    unfold FitsPanel at bad; push Not at bad
    choose g mem err using fun p : ↥(S ×ˢ T) => bad p (h.1 _ p.property)
    have inj : Function.Injective (fun p => (⟨g p,mem p⟩ : ↥I)) := by
      intro i j eq; have same : g i = g j := congrArg Subtype.val eq
      exact Subtype.ext (one (g j) _ i.property _ j.property (same ▸ err i) (err j))
    have count := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_coe,card_product] at count; exact sm.not_ge count

theorem grid_lower (he : 0 < e) (se : e ≤ 1/4) (h : Grid S T (24*e)) : S.card*T.card ≤ worst e := by
  obtain ⟨X,t,f,_,m,s⟩ := grid_panel he se h
  exact le_csSup (bounded he) ⟨X,t,f,m,s⟩

#print axioms grid_panel
#print axioms grid_lower
end
end ObjectiveTransport.Triple
