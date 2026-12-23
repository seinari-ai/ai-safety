import Pure.ObjectiveAttainment

/-! Physical row statements with unsigned absolute error. Each row has
one segment in the square and one live Bernoulli mean. -/
namespace ObjectiveTransport.Envelope
open Margin Finset
noncomputable section
variable {X : Type} {e x : ℝ}

def Row.laws (w : Row) := segment ℝ (w.ends false) (w.ends true)

theorem Row.in_square (w : Row) : w.laws ⊆ square :=
  (Convex.prod (convex_Icc _ _) (convex_Icc _ _)).segment_subset (w.valid _) (w.valid _)

theorem Row.image (w : Row) (x : ℝ) : (fun z => pred z x) '' w.laws =
    Set.Icc (min (pred (w.ends false) x) (pred (w.ends true) x))
      (max (pred (w.ends false) x) (pred (w.ends true) x)) := by
  let f := x • LinearMap.fst ℝ ℝ ℝ + (1-x) • LinearMap.snd ℝ ℝ ℝ
  exact (image_segment ℝ f.toAffineMap (w.ends false) (w.ends true)).trans (segment_eq_Icc' _ _)

theorem Row.exact (w : Row) (x : ℝ) : w.fits x ↔ ∃ z ∈ w.laws, pred z x = w.y := by
  change w.fits x ↔ w.y ∈ (fun z => pred z x) '' w.laws
  rw [w.image]; simp [fits,Bool.exists_bool]

def Row.reverse (w : Row) : Row where
  ends i := (1-(w.ends i).1,1-(w.ends i).2)
  y := 1-w.y
  valid i := by
    obtain ⟨⟨a,b⟩,c,d⟩ := w.valid i
    exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith,by dsimp; linarith⟩
  live := ⟨by linarith [w.live.2],by linarith [w.live.1]⟩

theorem Row.pred_reverse (w : Row) (i) (x) : pred (w.reverse.ends i) x = 1 - pred (w.ends i) x := by
  simp [pred,reverse]; ring

def Row.away (w : Row) (x e : ℝ) := ∀ z ∈ w.laws, e ≤ |pred z x-w.y|

theorem Row.above (w : Row) (h : w.peak x e) : w.away x e := by
  intro z hz
  have l := w.image x ▸ (show pred z x ∈ (fun v => pred v x) '' w.laws from ⟨z,hz,rfl⟩)
  exact le_trans (by linarith [(le_min (h false) (h true)).trans l.1]) (le_abs_self _)

theorem Row.sign (w : Row) (he : 0 < e) (h : w.away x e) : w.peak x e ∨ w.reverse.peak x e := by
  have miss : ¬ w.fits x := by
    intro ok; obtain ⟨z,hz,eq⟩ := (w.exact x).mp ok
    have := h z hz; rw [eq,sub_self,abs_zero] at this; exact he.not_ge this
  have atEnd (b) : e ≤ |pred (w.ends b) x-w.y| := by
    apply h; cases b
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  unfold fits at miss
  by_cases l : ∃ b, pred (w.ends b) x ≤ w.y
  · right; intro b; have lt := lt_of_not_ge (fun ge => miss ⟨l,b,ge⟩ : ¬ w.y ≤ pred (w.ends b) x)
    have t := atEnd b; rw [abs_of_neg (sub_neg.mpr lt)] at t
    rw [pred_reverse]; change 1-w.y+e ≤ _; linarith
  left; intro b; have lt := lt_of_not_ge (fun le => l ⟨b,le⟩ : ¬ pred (w.ends b) x ≤ w.y)
  have t := atEnd b; rw [abs_of_pos (sub_pos.mpr lt)] at t; linarith

def MarginAt (f : X → Row) (e : ℝ) := ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i, (f i).away t e

def FitsPanel (f : X → Row) (I : Finset X) := ∃ t ∈ Set.Icc (0:ℝ) 1,
  ∀ i ∈ I, ∃ z ∈ (f i).laws, pred z t = (f i).y

theorem segment_upper [Fintype X] (f : X → Row) (he : 0 < e) (h : MarginAt f e) :
    ∃ I : Finset X, I.card ≤ ⌊(coefficient + 32*e)/e⌋₊+3 ∧ ¬ FitsPanel f I := by
  classical
  let g (z : X × Bool) := if z.2 then f z.1 else (f z.1).reverse
  have signed : Peaks g 0 1 e := by
    intro t ht; obtain ⟨i,hi⟩ := h t ht
    rcases (f i).sign he hi with a|a
    · exact ⟨(i,true),a⟩
    · exact ⟨(i,false),a⟩
  obtain ⟨I,n,hit⟩ := upper g he signed
  refine ⟨I.image Prod.fst,card_image_le.trans n,?_⟩
  rintro ⟨t,ht,fit⟩
  obtain ⟨⟨i,b⟩,mem,good⟩ := hit t ht
  have exactRow := ((f i).exact t).mpr (fit i (mem_image_of_mem _ mem))
  cases b
  · obtain ⟨j,hj⟩ := exactRow.2
    have r : (f i).reverse.y < pred ((f i).reverse.ends j) t := good j
    rw [Row.pred_reverse] at r; change 1-(f i).y < _ at r; linarith
  · obtain ⟨j,hj⟩ := exactRow.1; exact hj.not_gt (good j)

theorem segment_lower (he : 0 < e) (se : e ≤ 1/32) :
    ∃ (X : Type) (_ : Fintype X) (f : X → Row), MarginAt f e ∧
      ∀ I : Finset X, I.card ≤ ⌊coefficient / delta (e+e^2)⌋₊ → FitsPanel f I := by
  obtain ⟨X,t,f,p,small⟩ := lower he se
  refine ⟨X,t,f,fun x hx => ?_,fun I hi => ?_⟩
  · obtain ⟨i,h⟩ := p x hx; exact ⟨i,(f i).above h⟩
  · obtain ⟨x,hx,ok⟩ := small I hi
    exact ⟨x,hx,fun i h => ((f i).exact x).mp (ok i h)⟩

#print axioms segment_upper
#print axioms segment_lower
end
end ObjectiveTransport.Envelope
