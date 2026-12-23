import Pure.ObjectiveSimplexMesh

/-! Complete any isolated Cartesian product to a physical finite panel.
One coordinate guard fills a gap; near the product, use its own normal. -/
namespace ObjectiveTransport.Simplex
open Finset
noncomputable section
variable {n : ℕ} {e : ℝ} {p q u : Vec n}

def dot (u p : Vec n) := ∑ i, u i * p i

def law (p u : Vec n) : Law n := (fun i => 1/2+(u i-dot u p)/4,1/2-dot u p/4)

theorem law_valid (hp : p ∈ simplex n) (b : ∀ i, |u i| ≤ 1) : law p u ∈ cube n := by
  have h : |dot u p| ≤ 1 := (estimate (v := p) b).trans (by simpa [abs_of_nonneg, hp.1] using hp.2)
  obtain ⟨a,c⟩ := abs_le.mp h
  refine ⟨fun i => ?_,by simp only [law,Set.mem_Icc]; constructor <;> linarith⟩
  obtain ⟨l,r⟩ := abs_le.mp (b i); simp only [law,Set.mem_Icc]; constructor <;> linarith

theorem law_eval (p u q : Vec n) : pred (law p u) q = 1/2+dot u (q-p)/4 := by
  have eq : dot u (q-p) = dot u q-dot u p := by simp [dot,mul_sub,sum_sub_distrib]
  have l : ∑ i, ((law p u).1 i-(law p u).2)*q i = dot u q/4 := by
    rw [dot,div_eq_mul_inv,Finset.sum_mul]; apply sum_congr rfl; intro i _; unfold law; dsimp; ring
  rw [pred,l,eq]; unfold law; dsimp; ring

theorem strip (he : 0 < e) (se : e ≤ 1/4) (hp : p ∈ simplex n) (b : ∀ i, |u i| ≤ 1) :
    ∃ w : Row n, w.y = 1/2-2*e ∧ w.away (2*e) p ∧ ∀ q, 8*e ≤ |dot u (q-p)| → w.fits q := by
  let w : Row n := ⟨law p u,law p (-u),1/2-2*e,law_valid hp b,
    law_valid hp (fun i => by simpa using b i),by constructor <;> linarith⟩
  have l (q : Vec n) : pred w.a q = 1/2+dot u (q-p)/4 := law_eval ..
  have r (q : Vec n) : pred w.b q = 1/2-dot u (q-p)/4 := by
    change pred (law p (-u)) q = _; rw [law_eval]; simp [dot,neg_div,sub_eq_add_neg]
  refine ⟨w,rfl,fun z hz => ?_,fun q h => ?_⟩
  · have h : pred z p ∈ (fun z => pred z p) '' w.laws := ⟨z,hz,rfl⟩
    rw [w.image,l,r] at h; simp [dot] at h
    apply le_trans _ (le_abs_self _); change _ ≤ pred z p-(1/2-2*e); linarith
  · rw [w.exact,l,r]; change min _ _ ≤ 1/2-2*e ∧ 1/2-2*e ≤ max _ _
    rcases le_abs.mp h with t|t
    · exact ⟨min_le_of_right_le (by linarith),le_max_of_le_left (by linarith)⟩
    · exact ⟨min_le_of_left_le (by linarith),le_max_of_le_right (by linarith)⟩

variable {X : Type} [Fintype X]

theorem guard (he : 0 < e) (se : e ≤ 1/4) (p : X → Vec n)
    (prod : ∀ f : Fin n → X, ∃ x : X, ∀ i, p x i = p (f i) i)
    (iso : ∀ x, ∃ u : Vec n, (∀ i, |u i| ≤ 1) ∧ ∀ y, x ≠ y → 8*(n+1:ℝ)*e ≤ |∑ i, u i*(p y i - p x i)|)
    (hq : q ∈ simplex n) :
    ∃ w : Row n, w.y = 1/2-2*e ∧ w.away (2*e) q ∧
      ∀ x y, ¬ w.fits (p x) → ¬ w.fits (p y) → x = y := by
  by_cases h : ∀ i, ∃ x, |p x i - q i| ≤ 8*e
  · choose f hf using h
    obtain ⟨x,hx⟩ := prod f
    obtain ⟨u,bu,sep⟩ := iso x
    obtain ⟨w,v,m,ok⟩ := strip he se hq bu
    have close : |dot u (p x-q)| ≤ n*(8*e) := by
      apply (estimate (v := p x-q) bu).trans
      simpa using sum_le_card_nsmul univ (fun i => |(p x-q) i|) (8*e) (fun i _ => by
        rw [Pi.sub_apply,hx]; exact hf i)
    have unique (y) (bad : ¬ w.fits (p y)) : x = y := by
      by_contra ne; apply bad; apply ok
      have eq : (∑ i, u i*(p y i-p x i)) = dot u (p y-q)-dot u (p x-q) := by
        simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]; ring
      have t := sep y ne; rw [eq] at t
      linarith [abs_sub (dot u (p y-q)) (dot u (p x-q))]
    exact ⟨w,v,m,fun i j mi mj => (unique i mi).symm.trans (unique j mj)⟩
  · push Not at h; obtain ⟨i,hi⟩ := h
    let u : Vec n := fun j => if i = j then 1 else 0
    obtain ⟨w,v,m,ok⟩ := strip he se hq (u := u) (fun j => by unfold u; split <;> norm_num)
    exact ⟨w,v,m,fun x _ miss => (miss (ok _ (by simpa [dot,u,ite_mul] using (hi x).le))).elim⟩

theorem grid_lower (he : 0 < e) (se : e ≤ 1/4) (p : X → Vec n) (valid : ∀ x, p x ∈ simplex n)
    (prod : ∀ f : Fin n → X, ∃ x : X, ∀ i, p x i = p (f i) i)
    (iso : ∀ x, ∃ u : Vec n, (∀ i, |u i| ≤ 1) ∧ ∀ y, x ≠ y → 8*(n+1:ℝ)*e ≤ |∑ i, u i*(p y i - p x i)|) :
    Fintype.card X ≤ worst n e := by
  classical
  obtain ⟨m,pm,hm⟩ := meshSize n he
  obtain ⟨M,_,inM,cover⟩ := mesh pm hm
  choose f y peak one using fun q : ↥M => guard he se p prod iso (inM _ q.property)
  apply le_csSup (bounded n he)
  refine ⟨↥M,inferInstance,f,fun q hq => ?_,fun I sm => ?_⟩
  · obtain ⟨q',hq',near⟩ := cover q hq
    exact ⟨⟨q',hq'⟩,fun z hz => le_trans (by linarith) (Row.move (peak ⟨q',hq'⟩) near z hz)⟩
  · by_contra! bad
    unfold FitsPanel at bad; push Not at bad
    choose g mem err using fun x => bad (p x) (valid x)
    have inj : Function.Injective (fun x => (⟨g x,mem x⟩ : ↥I)) := by
      intro i j eq; have same : g i = g j := congrArg Subtype.val eq
      exact one (g j) i j (same ▸ err i) (err j)
    have count := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe] at count; exact sm.not_ge count

#print axioms grid_lower
end
end ObjectiveTransport.Simplex
