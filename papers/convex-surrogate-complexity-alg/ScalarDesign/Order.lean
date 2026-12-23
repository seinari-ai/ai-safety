import ScalarDesign.Faces

/-!
Order extraction for arbitrary calibrated convex sections. Anchor order is
inherited by each incidence copy relative to every other owner's anchor.
-/

open Set ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Faces

variable {A J : Type*}

/-- Distinct real keys encode a total order; the middle entry must be outside. -/
def Orders (T : J → Triple A) (r : A → ℝ) :=
  Function.Injective r ∧ ∀ j, r (T j).x < r (T j).b ↔ r (T j).z < r (T j).b

/-- A report forbidden on the whole edge cannot separate two pure marks. -/
theorem same_side {F G : ℝ → ℝ} (hF : ConvexOn ℝ univ F) (hG : ConvexOn ℝ univ G)
    {x t z : ℝ} (hx : F x < F t) (hz : G z < G t)
    (h : ∀ p q : ℝ, 0 < p → 0 < q → ¬ ∀ u, mix p q F G t ≤ mix p q F G u) :
    x < t ↔ z < t := by
  constructor
  · intro hxt
    rcases lt_trichotomy z t with hzt|e|htz
    · exact hzt
    · exact (hz.ne (congrArg G e)).elim
    obtain ⟨p,q,hp,hq,hu⟩ := crossing hF hG hxt htz hx hz
    exact (h p q hp hq hu).elim
  · intro hzt
    rcases lt_trichotomy x t with hxt|e|htx
    · exact hxt
    · exact (hx.ne (congrArg F e)).elim
    obtain ⟨p,q,hp,hq,hu⟩ := crossing hG hF hzt htx hz hx
    exact (h q p hq hp (fun u => by simpa only [mix,add_comm] using hu u)).elim

theorem mark {F : ℝ → ℝ} {f : ℝ → Option A} {a : A} (h : Gap F f {some a}) :
    ∃ r, f r = some a ∧ ∀ t, f t ≠ some a → F r < F t := by
  obtain ⟨_,x,ε,he,hx⟩ := h
  have good (t) (ht : f t ≠ some a) := (lt_add_of_pos_right (F x) he).trans_le (hx t ht)
  exact ⟨x,by_contra fun hn => (good x hn).false,good⟩

theorem extract {T : J → Triple A} {L : Atom A J → ℝ → ℝ} {f : ℝ → Option A}
    (hc : ConvexLoss L) (h : Meets T L f) : ∃ r, Orders T r := by
  obtain ⟨h0,h1,h2⟩ := (meets_iff T L f).mp h
  choose r hr hs using fun a => mark (h0 a)
  have hc0 (j : J) (d : Bool) : Gap (L (.inr (j,d))) f {some (endpt (T j) d)} := by
    have e (F G : ℝ → ℝ) : mix 0 1 F G = G := by ext; simp [mix]
    simpa only [e] using h1 j d 0 1 le_rfl zero_le_one (by norm_num)
  choose s _ hs' using fun j d => mark (hc0 j d)
  have eqs (j : J) (d : Bool) :
      r (endpt (T j) d) < r (T j).b ↔ s j d < r (T j).b := by
    have hn : f (r (T j).b) ≠ some (endpt (T j) d) := by
      rw [hr]; exact fun he => endpt_ne (T j) d (Option.some.inj he.symm)
    refine same_side (hc _) (hc _) (hs _ _ hn) (hs' j d _ hn) (fun p q hp hq hu => ?_)
    exact hn ((h1 j d p q hp.le hq.le (add_pos hp hq)).best hu)
  refine ⟨r,fun x y he => Option.some.inj ((hr x).symm.trans (he ▸ hr y)),fun j => ?_⟩
  refine (eqs j false).trans (Iff.trans ?_ (eqs j true).symm)
  have H (d : Bool) : f (r (T j).b) ≠ some (endpt (T j) d) := by
    rw [hr]; exact fun he => endpt_ne (T j) d (Option.some.inj he.symm)
  refine same_side (hc _) (hc _) (hs' j false _ (H false)) (hs' j true _ (H true))
    (fun p q hp hq hu => ?_)
  have hh := (h2 j p q hp.le hq.le (add_pos hp hq)).best hu
  rw [hr] at hh
  exact forbids (T j) _ _ hh

/-- The standard reduction from betweenness to two exclusions. -/
def forbidEnds (t : Triple A) (d : Bool) : Triple A :=
  if d then ⟨t.x,t.z,t.b,t.xz,t.zb.symm,t.xb⟩ else ⟨t.b,t.x,t.z,t.xb.symm,t.xz.symm,t.zb.symm⟩

theorem between_iff (T : J → Triple A) (r : A → ℝ) :
    Orders (fun w : J × Bool => forbidEnds (T w.1) w.2) r ↔ Function.Injective r ∧
    ∀ j, (r (T j).x < r (T j).b ∧ r (T j).b < r (T j).z) ∨
      (r (T j).z < r (T j).b ∧ r (T j).b < r (T j).x) := by
  constructor
  · rintro ⟨hinj,h⟩
    refine ⟨hinj,fun j => ?_⟩
    have hx : r (T j).b < r (T j).x ↔ r (T j).z < r (T j).x := h (j,false)
    have hz : r (T j).x < r (T j).z ↔ r (T j).b < r (T j).z := h (j,true)
    rcases (hinj.ne (T j).xz).lt_or_gt with hlt|hgt
    · exact Or.inl ⟨lt_of_le_of_ne (le_of_not_gt (mt hx.mp hlt.not_gt)) (hinj.ne (T j).xb),
        hz.mp hlt⟩
    exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt (mt hz.mpr hgt.not_gt)) (hinj.ne (T j).zb),
      hx.mpr hgt⟩
  · rintro ⟨hinj,h⟩
    refine ⟨hinj,?_⟩
    rintro ⟨j,d⟩
    cases d <;> simp only [forbidEnds,Bool.false_eq_true,if_false,if_true] <;>
      rcases h j with ⟨h1,h2⟩|⟨h1,h2⟩ <;> constructor <;> intro <;> linarith

end ScalarDesign.Faces
