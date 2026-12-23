import Universal.Points
import Universal.Extension

/-! # Countably many finite-valued menus on an eight-coordinate half-space
A quadratic polynomial cuts out one exposed ray. Three variable quadratic terms
then give exactly the charts used in the rigidity proof.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Universal.Nine
open Sites

private def coord (i : Fin 8) : Row Space := AffineMap.proj i

/-- The polynomial `1 - (s - dy m)^2 / (dy m / 2)^2` on the ray `(1,s,s²)`. -/
def ell (m : ℕ) : Row Space := coord 1 - ((dy m / 2)^2)⁻¹ •
  (coord 3 - (2 * dy m) • coord 2 + (dy m)^2 • coord 1)

def first (m : ℕ) := ell m - coord 1 + coord 4

def second (m : ℕ) := ell m - coord 4

private theorem ell_raw (m : ℕ) (s x P Q A B : ℝ) :
    ell m (raw s x P Q A B) = (P+Q) * (1 - (s - dy m)^2 / (dy m / 2)^2) := by
  change P + Q - ((dy m / 2)^2)⁻¹ * ((P+Q)*s^2 - 2*dy m*((P+Q)*s) + (dy m)^2*(P+Q)) = _
  rw [div_eq_mul_inv ((s - dy m)^2)]
  ring

private theorem on_ray (m : ℕ) (x P Q A B : ℝ) :
    first m (raw (dy m) x P Q A B) = P ∧ second m (raw (dy m) x P Q A B) = Q := by
  change ell m _ - (P+Q) + P = P ∧ ell m _ - P = Q
  rw [ell_raw]
  constructor <;> ring_nf

private theorem far {s : ℝ} (m : ℕ) (hs : s ∈ rays) (hne : s ≠ dy m) : dy m / 2 ≤ |s - dy m| := by
  rcases hs with rfl | ⟨j,rfl⟩
  · rw [zero_sub,abs_neg,abs_of_pos (dy_pos m)]
    linarith [dy_pos m]
  have mono : Antitone dy := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rcases lt_trichotomy m j with h | h | h
  · have h' := mono (Nat.succ_le_iff.mpr h)
    rw [dy_step] at h'
    linarith [neg_le_abs (dy j - dy m)]
  · exact (hne (congrArg dy h.symm)).elim
  · have h' := mono (Nat.succ_le_iff.mpr h)
    rw [dy_step] at h'
    linarith [le_abs_self (dy j - dy m),dy_pos m]

private theorem off_ray {s P Q : ℝ} (m : ℕ) (hs : s ∈ rays) (hne : s ≠ dy m)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (x A B : ℝ) :
    first m (raw s x P Q A B) ≤ 0 ∧ second m (raw s x P Q A B) ≤ 0 := by
  have hpos : 0 < dy m / 2 := half_pos (dy_pos m)
  have h : 1 ≤ (s - dy m)^2 / (dy m / 2)^2 := by
    apply (one_le_div (sq_pos_of_ne_zero hpos.ne')).mpr
    rw [sq_le_sq,abs_of_pos hpos]
    exact far m hs hne
  have h' := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hp hq) (sub_nonpos.mpr h)
  change ell m _ - (P+Q) + P ≤ 0 ∧ ell m _ - P ≤ 0
  rw [ell_raw]
  constructor <;> linarith

/-- Minimize a finite real outcome cost. -/
def poly (z : Space) (m : ℕ) (r : Reply) :=
  r.1^2 + r.2.1^2 + r.2.2^2 + z 5 * r.2.1^2 + z 6 * (r.2.1 + r.2.2)^2 -
    2*r.1*z 0 - 2*r.2.1*first m z - 2*r.2.2*second m z

def loss (z : Space) (m : ℕ) (r : Reply) := poly z m r + z 7 * fee m r

def score (m : ℕ) (r : Reply) : Row Space :=
  (2*r.1) • coord 0 + (2*r.2.1) • first m + (2*r.2.2) • second m -
  (AffineMap.const ℝ Space (r.1^2 + r.2.1^2 + r.2.2^2) + r.2.1^2 • coord 5 +
    (r.2.1 + r.2.2)^2 • coord 6 + fee m r • coord 7)

theorem score_eq (z : Space) (m : ℕ) (r : Reply) : score m r z = -loss z m r := by
  change 2*r.1*z 0 + 2*r.2.1*first m z + 2*r.2.2*second m z -
    (r.1^2 + r.2.1^2 + r.2.2^2 + r.2.1^2 * z 5 + (r.2.1 + r.2.2)^2 * z 6 +
      fee m r * z 7) = _
  unfold loss poly
  ring

private theorem attains (z : Space) (hz : z ∈ Domain) (m : ℕ) :
    ∃ a : Cube, ∀ b : Cube, loss z m a.val ≤ loss z m b.val := by
  have h : Continuous (poly z m) := by unfold poly; fun_prop
  have h' : LowerSemicontinuous (loss z m) := h.lowerSemicontinuous.add (fee_lsc m hz)
  obtain ⟨a,ha,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn cube_nonempty cube_compact
    (h'.lowerSemicontinuousOn _)
  exact ⟨⟨a,ha⟩, fun b => isMinOn_iff.mp hmin b.val b.property⟩

private theorem picker (z : Space) (m : ℕ) :
    ∃ a : Cube, z ∈ Domain → ∀ b : Cube, loss z m a.val ≤ loss z m b.val := by
  by_cases h : z ∈ Domain
  · obtain ⟨a,ha⟩ := attains z h m
    exact ⟨a, fun _ => ha⟩
  · exact ⟨⟨_,cube_nonempty.choose_spec⟩,fun hz => (h hz).elim⟩

def opt (z : Space) (m : ℕ) : Cube := (picker z m).choose

theorem best {z : Space} (hz : z ∈ Domain) (m : ℕ) (b : Cube) :
    loss z m (opt z m).val ≤ loss z m b.val := (picker z m).choose_spec hz b

private theorem force {u v w : ℝ} (h : u^2 + v^2 + w^2 ≤ 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have := sq_nonneg u
  have hv := sq_nonneg v
  have hw := sq_nonneg w
  exact ⟨by_contra fun ne => by linarith [sq_pos_of_ne_zero ne],
    by_contra fun ne => by linarith [sq_pos_of_ne_zero ne],
    by_contra fun ne => by linarith [sq_pos_of_ne_zero ne]⟩

private theorem base_loss (s x p q A B : ℝ) (m : ℕ) (r : Reply) :
    loss (base s x p q A B) m r =
      r.1^2 + r.2.1^2 + r.2.2^2 + A*r.2.1^2 + B*(r.2.1+r.2.2)^2 - 2*r.1*x -
      2*r.2.1*first m (base s x p q A B) - 2*r.2.2*second m (base s x p q A B) := by
  exact (add_eq_left.mpr (zero_mul _))

def key (s x p q : ℝ) (m : ℕ) : Reply := if s = dy m then (x,p,q) else (x,0,0)

theorem key_mem {x p q : ℝ} (hx : x ∈ UnitSeg) (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg)
    (s : ℝ) (m : ℕ) : key s x p q m ∈ Cube := by
  unfold key
  split
  · exact ⟨hx,hp,hq⟩
  · exact ⟨hx,zero_seg,zero_seg⟩

private theorem key_unique {s x p q A B : ℝ} (hs : s ∈ rays) (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg)
    (ha : A ∈ UnitSeg) (hb : B ∈ UnitSeg) (m : ℕ) (r : Cube)
    (h : loss (base s x p q A B) m r.val ≤ loss (base s x p q A B) m (key s x p q m)) :
    r.val = key s x p q m := by
  have he : ∀ u v : ℝ, (r.val.1-x)^2 + (r.val.2.1-u)^2 + (r.val.2.2-v)^2 ≤ 0 →
      r.val = (x,u,v) := by
    intro u v h
    obtain ⟨h₁,h₂,h₃⟩ := force h
    exact Prod.ext (sub_eq_zero.mp h₁) (Prod.ext (sub_eq_zero.mp h₂) (sub_eq_zero.mp h₃))
  rw [base_loss,base_loss] at h
  unfold base at h
  by_cases hm : s = dy m
  · subst s
    obtain ⟨h₁,h₂⟩ := on_ray m x ((1+A)*p+B*(p+q)) (q+B*(p+q)) A B
    simp only [key,if_true,h₁,h₂] at h ⊢
    apply he
    linarith only [h,mul_nonneg ha.1 (sq_nonneg (r.val.2.1-p)),
      mul_nonneg hb.1 (sq_nonneg (r.val.2.1+r.val.2.2-p-q))]
  · have hpq := mul_nonneg hb.1 (add_nonneg hp.1 hq.1)
    obtain ⟨h₁,h₂⟩ := off_ray m hs hm
      (add_nonneg (mul_nonneg (add_nonneg zero_le_one ha.1) hp.1) hpq) (add_nonneg hq.1 hpq) x A B
    simp only [key,if_neg hm] at h ⊢
    apply he
    linarith only [h,mul_nonneg ha.1 (sq_nonneg r.val.2.1),
      mul_nonneg hb.1 (sq_nonneg (r.val.2.1+r.val.2.2)),
      mul_nonpos_of_nonneg_of_nonpos r.property.2.1.1 h₁,
      mul_nonpos_of_nonneg_of_nonpos r.property.2.2.1 h₂]

theorem base_opt {s x p q A B : ℝ} (hs : s ∈ rays) (hx : x ∈ UnitSeg)
    (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg) (ha : A ∈ UnitSeg) (hb : B ∈ UnitSeg) (m : ℕ) :
    (opt (base s x p q A B) m).val = key s x p q m :=
  key_unique hs hp hq ha hb _ _ (best (tests_sub (base_mem hs hx hp hq ha hb)) m
    ⟨_,key_mem hx hp hq s m⟩)

private theorem lift_loss (i m : ℕ) (r : Reply) : loss (lift i) m r = cost i m r - c i ^ 2 := by
  have h₀ : ell m (lift i) = 0 := by
    change (0 : ℝ) - ((dy m / 2)^2)⁻¹ * (0 - 2*dy m*0 + (dy m)^2*0) = _
    ring
  have h₁ : first m (lift i) = 0 := by change ell m _ - 0 + 0 = _; simp [h₀]
  have h₂ : second m (lift i) = 0 := by change ell m _ - 0 = _; simp [h₀]
  unfold loss poly cost
  rw [h₁,h₂]
  simp [lift,axis]
  ring

private theorem lift_unique (i m : ℕ) (r : Cube)
    (h : loss (lift i) m r.val ≤ loss (lift i) m (key (dy (color i)) (c i) (e i) 0 m)) :
    r.val = key (dy (color i)) (c i) (e i) 0 m := by
  rw [lift_loss, lift_loss, sub_le_sub_iff_right] at h
  by_cases he : color i = m
  · subst m
    simp only [key,if_true] at h ⊢
    exact own i _ h
  · have hn : dy (color i) ≠ dy m := by
      intro ht
      have hmono : StrictAnti dy := strictAnti_nat_of_succ_lt (fun j => by rw [dy_step]; linarith [dy_pos j])
      exact he (hmono.injective ht)
    simp only [key,if_neg hn] at h ⊢
    exact other he _ h

theorem lift_opt (i m : ℕ) :
    (opt (lift i) m).val = key (dy (color i)) (c i) (e i) 0 m :=
  lift_unique i m _ (best (tests_sub (lift_mem i)) m
    ⟨_,key_mem (center_seg i) (es i) zero_seg _ _⟩)

def menus : Menus Domain tests ℕ Cube where
  compact := tests_compact
  sub := tests_sub
  row := fun m r => score m r.val
  opt := opt
  wins := by
    intro z hz m r
    rw [score_eq,score_eq,neg_le_neg_iff]
    exact best hz m r
  strict := by
    intro z hz m r hne
    rw [score_eq,score_eq,neg_lt_neg_iff]
    by_contra! h
    apply hne
    apply Subtype.ext
    rcases hz with ⟨s,hs,x,hx,p,hp,q,hq,A,ha,B,hb,rfl⟩ | ⟨i,rfl⟩
    · rw [base_opt hs hx hp hq ha hb] at h ⊢
      exact (key_unique hs hp hq ha hb m r h).symm
    · rw [lift_opt] at h ⊢
      exact (lift_unique i m r h).symm

abbrev Label := (ℕ → Cube) ⊕ Space

def label := menus.label

theorem label_eq {x y : Space} (hx : x ∈ tests) (hy : y ∈ tests) :
    label x = label y ↔ ∀ m, (opt x m).val = (opt y m).val := by
  rw [label,menus.label_on hx,menus.label_on hy,Sum.inl.injEq]
  exact ⟨fun h m => congrArg Subtype.val (congrFun h m), fun h => funext fun m => Subtype.ext (h m)⟩

theorem variable_base {s x p q A B : ℝ} (hs : s ∈ rays) (hx : x ∈ UnitSeg)
    (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg) (ha : A ∈ UnitSeg) (hb : B ∈ UnitSeg) :
    label (base s x p q A B) = label (base s x p q 0 0) := by
  apply (label_eq (base_mem hs hx hp hq ha hb) (base_mem hs hx hp hq zero_seg zero_seg)).mpr
  intro m
  rw [base_opt hs hx hp hq ha hb,base_opt hs hx hp hq zero_seg zero_seg]

theorem lift_label (i : ℕ) : label (lift i) = label (base (dy (color i)) (c i) (e i) 0 0 0) := by
  apply (label_eq (lift_mem i) (base_mem (ray _) (center_seg i) (es i) zero_seg zero_seg zero_seg)).mpr
  intro m
  rw [lift_opt,base_opt (ray _) (center_seg i) (es i) zero_seg zero_seg zero_seg]

theorem base_diff (m : ℕ) {x p r : ℝ} (hx : x ∈ UnitSeg)
    (hp : p ∈ UnitSeg) (hr : r ∈ UnitSeg) (hne : p ≠ r) :
    label (base (dy m) x p 0 0 0) ≠ label (base (dy m) x r 0 0 0) := by
  intro he
  have h := (label_eq (base_mem (ray m) hx hp zero_seg zero_seg zero_seg)
    (base_mem (ray m) hx hr zero_seg zero_seg zero_seg)).mp he m
  rw [base_opt (ray m) hx hp zero_seg zero_seg zero_seg,
    base_opt (ray m) hx hr zero_seg zero_seg zero_seg] at h
  simp [key,hne] at h

end Universal.Nine
