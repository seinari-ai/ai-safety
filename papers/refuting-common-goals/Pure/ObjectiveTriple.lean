import Pure.ObjectiveMargin

/-! Three objective channels. A weight (x,y) denotes the distribution
(x,y,1-x-y). A row's admissible triples of Bernoulli means form one segment. -/
namespace ObjectiveTransport.Triple
open Finset
noncomputable section
abbrev Point := ℝ × ℝ
abbrev Law := ℝ × ℝ × ℝ

def simplex : Set Point := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
def cube : Set Law := Set.Icc (0:ℝ) 1 ×ˢ Margin.square

def pred (z : Law) (p : Point) := p.1*z.1 + p.2*z.2.1 + (1-p.1-p.2)*z.2.2

structure Row where
  a : Law
  b : Law
  y : ℝ
  left : a ∈ cube
  right : b ∈ cube
  live : y ∈ Set.Icc (0:ℝ) 1

def Row.laws (w : Row) := segment ℝ w.a w.b
def Row.fits (w : Row) (p : Point) := ∃ z ∈ w.laws, pred z p = w.y
def Row.away (w : Row) (e : ℝ) (p : Point) := ∀ z ∈ w.laws, e ≤ |pred z p-w.y|
variable {X : Type} {e : ℝ}
def MarginAt (f : X → Row) (e : ℝ) := ∀ p ∈ simplex, ∃ i, (f i).away e p
def FitsPanel (f : X → Row) (I : Finset X) := ∃ p ∈ simplex, ∀ i ∈ I, (f i).fits p
def needs (e : ℝ) := {k : ℕ | ∃ (X : Type) (_ : Fintype X) (f : X → Row), MarginAt f e ∧
    ∀ I : Finset X, I.card < k → FitsPanel f I}
def worst (e : ℝ) := sSup (needs e)

def dot (u p : Point) := u.1*p.1+u.2*p.2
def slope (z : Law) : Point := (z.1-z.2.2,z.2.1-z.2.2)

theorem pred_sub (z : Law) (p q : Point) : pred z q - pred z p = dot (slope z) (q-p) := by
  simp [pred,dot,slope]; ring

theorem slope_bound {z : Law} (h : z ∈ cube) : |(slope z).1| ≤ 1 ∧ |(slope z).2| ≤ 1 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,g,f⟩ := h
  simp only [slope,abs_le]; constructor <;> constructor <;> linarith

theorem Row.valid (w : Row) : w.laws ⊆ cube :=
  (Convex.prod (convex_Icc _ _) (Convex.prod (convex_Icc _ _) (convex_Icc _ _))).segment_subset w.left w.right

theorem Row.image (w : Row) (p : Point) : (fun z => pred z p) '' w.laws =
    Set.Icc (min (pred w.a p) (pred w.b p)) (max (pred w.a p) (pred w.b p)) := by
  let f : Law →ₗ[ℝ] ℝ :=
    { toFun := fun z => pred z p
      map_add' := by intros; simp [pred]; ring
      map_smul' := by intros; simp [pred]; ring }
  exact (image_segment ℝ f.toAffineMap w.a w.b).trans (segment_eq_Icc' _ _)

theorem Row.exact (w : Row) (p : Point) : w.fits p ↔
    min (pred w.a p) (pred w.b p) ≤ w.y ∧ w.y ≤ max (pred w.a p) (pred w.b p) := by
  change w.y ∈ (fun z => pred z p) '' w.laws ↔ _
  rw [w.image]; rfl

theorem Row.sign (w : Row) {p : Point} (he : 0 < e) (h : w.away e p) :
    (e ≤ pred w.a p-w.y ∧ e ≤ pred w.b p-w.y) ∨
    (pred w.a p-w.y ≤ -e ∧ pred w.b p-w.y ≤ -e) := by
  have miss : ¬ w.fits p := by
    rintro ⟨z,hz,eq⟩; have := h z hz; rw [eq,sub_self,abs_zero] at this; exact he.not_ge this
  rw [w.exact] at miss
  have a := h _ (left_mem_segment ℝ _ _); have b := h _ (right_mem_segment ℝ _ _)
  rcases le_abs.mp a with u|u <;> rcases le_abs.mp b with v|v
  · exact Or.inl ⟨u,v⟩
  · exact (miss ⟨min_le_of_right_le (by linarith),le_max_of_le_left (by linarith)⟩).elim
  · exact (miss ⟨min_le_of_left_le (by linarith),le_max_of_le_right (by linarith)⟩).elim
  · exact Or.inr ⟨by linarith,by linarith⟩

/-- Point-line incidence input: bounded normals suffice for separation.
Rescale by √2 to convert to perpendicular Euclidean distance. -/
def LineBound (δ : ℝ) (N : ℕ) := ∀ (P : Finset Point), (∀ p ∈ P, p ∈ simplex) →
    (∀ p ∈ P, ∃ u : Point, |u.1| ≤ 1 ∧ |u.2| ≤ 1 ∧ ∀ q ∈ P, p ≠ q → δ ≤ |dot u (q-p)|) → P.card ≤ N

/-- A Cartesian product configuration; its holes admit axis-parallel guards. -/
def Grid (S T : Finset ℝ) (δ : ℝ) := (∀ p ∈ S ×ˢ T, p ∈ simplex) ∧
    ∀ p ∈ S ×ˢ T, ∃ u : Point, |u.1| ≤ 1 ∧ |u.2| ≤ 1 ∧
      ∀ q ∈ S ×ˢ T, p ≠ q → δ ≤ |dot u (q-p)|

variable {n : ℕ}

theorem lipschitz {z : Law} (hz : z ∈ cube) (p q : Point) :
    |pred z q-pred z p| ≤ |q.1-p.1|+|q.2-p.2| := by
  rw [pred_sub,dot]; apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]; obtain ⟨a,b⟩ := slope_bound hz
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) a) (mul_le_of_le_one_left (abs_nonneg _) b)

theorem Row.move {p q : Point} {r : ℝ} {w : Row} (h : w.away e p)
    (near : |q.1-p.1|+|q.2-p.2| ≤ r) : w.away (e-r) q := by
  intro z hz
  linarith [(abs_sub_abs_le_abs_sub (pred z p - w.y) (pred z q - w.y)),
    show |pred z p-w.y-(pred z q-w.y)| ≤ r from by rw [sub_sub_sub_cancel_right,abs_sub_comm]; exact (lipschitz (w.valid hz) p q).trans near,h z hz]

theorem mesh (he : 0 < e) (hn : 8 ≤ (n:ℝ)*e) :
    ∃ S : Finset Point, S.card ≤ (n+1)^2 ∧ (∀ p ∈ S, p ∈ simplex) ∧
    ∀ q ∈ simplex, ∃ p ∈ S, |q.1-p.1|+|q.2-p.2| ≤ e/4 := by
  classical
  have pos : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : (0:ℝ)<n*e) he.le
  have round (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : ∃ i : Fin (n+1),
      (i.val:ℝ)/n ≤ x ∧ |x-(i.val:ℝ)/n| ≤ e/8 := by
    have le := Nat.floor_le (mul_nonneg pos.le a)
    have hi : ⌊(n:ℝ)*x⌋₊ ≤ n := by exact_mod_cast le.trans (mul_le_of_le_one_right pos.le b)
    refine ⟨⟨_,Nat.lt_succ_of_le hi⟩,?_⟩
    have low : (⌊(n:ℝ)*x⌋₊:ℝ)/n ≤ x := (div_le_iff₀ pos).mpr (by linarith)
    refine ⟨low,?_⟩; rw [abs_of_nonneg (sub_nonneg.mpr low)]
    field_simp; linarith [Nat.lt_floor_add_one (x*(n:ℝ))]
  let f (i : Fin (n+1) × Fin (n+1)) : Point := (i.1.val/(n:ℝ),i.2.val/(n:ℝ))
  refine ⟨(univ.image f).filter (· ∈ simplex),(card_filter_le _ _).trans (card_image_le.trans
    (by simp [sq])),fun p hp => (mem_filter.mp hp).2,fun q hq => ?_⟩
  obtain ⟨a,b,c⟩ := hq
  obtain ⟨i,l,d⟩ := round q.1 a (by linarith)
  obtain ⟨j,m,g⟩ := round q.2 b (by linarith)
  exact ⟨f (i,j),mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),by
    simp only [simplex,Set.mem_ofPred_eq,f]; exact ⟨by positivity,by positivity,by linarith⟩⟩,
    by dsimp [f]; linarith⟩

theorem count_le {k : ℕ} (h : ∀ {X : Type} [Fintype X] (f : X → Row), MarginAt f e →
    ∃ I : Finset X, I.card ≤ k ∧ ¬ FitsPanel f I) : ∀ n ∈ needs e, n ≤ k := by
  rintro n ⟨X,fin,f,m,sm⟩
  obtain ⟨I,b,fail⟩ := h f m
  exact le_of_not_gt fun lt => fail (sm I (b.trans_lt lt))

theorem bounded (he : 0 < e) : BddAbove (needs e) := by
  classical
  let n := ⌊8/e⌋₊ + 1
  have large : 8/e < (n:ℝ) := by unfold n; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨S,b,valid,cover⟩ := mesh he ((div_lt_iff₀ he).mp large).le
  refine ⟨(n+1)^2,count_le ?_⟩
  intro X _ f m
  choose g hg using fun p : ↥S => m p (valid _ p.property)
  refine ⟨univ.image g,card_image_le.trans (by simpa using b),?_⟩
  rintro ⟨q,hq,fit⟩
  obtain ⟨p,hp,near⟩ := cover q hq
  obtain ⟨z,hz,eq⟩ := fit _ (mem_image_of_mem g (mem_univ ⟨p,hp⟩))
  have t := Row.move (hg ⟨p,hp⟩) near z hz
  rw [eq,sub_self,abs_zero] at t; linarith

#print axioms bounded
end
end ObjectiveTransport.Triple
