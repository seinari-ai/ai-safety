import Pure.ObjectiveSpacing
import Pure.ObjectiveGap

/-! For every parameter construct a segment witnessing the requested margin
but permitting exact agreement at all except possibly one packed node. -/
namespace ObjectiveTransport.Envelope
open Margin
noncomputable section
variable {n : ℕ} {e x : ℝ}

def Row.fits (w : Row) (x : ℝ) := (∃ b, pred (w.ends b) x ≤ w.y) ∧ (∃ b, w.y ≤ pred (w.ends b) x)

theorem local_witness (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (he : 0 < e) (se : e ≤ 1/16)
    (sep : ∀ i j, i ≠ j → delta e ≤ |F (p i)-F (p j)|) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : Row, w.peak x e ∧ ∀ i j, ¬ w.fits (p i) → ¬ w.fits (p j) → i = j := by
  let h := width e x
  have lo : 2*e ≤ h := by unfold h width; linarith [mul_le_mul_of_nonneg_left (K_low x) he.le]
  have hi : 3*h/2 ≤ 4*e := by unfold h width; linarith [mul_le_mul_of_nonneg_left (K_high hx) he.le]
  have pos : 0 < h := by linarith
  have spaced (i j) (ne : i ≠ j) (a : |p i-x| ≤ 3*h/2) (b : |p j-x| ≤ 3*h/2) : h ≤ |p i-p j| :=
    spacing he se (a.trans hi) (b.trans hi) (sep i j ne)
  have edge (w : Row) (peak : w.peak x e) (bad : ∀ i, ¬ w.fits (p i) → |p i-x| ≤ 2*e)
      (close : ∀ i j, ¬ w.fits (p i) → ¬ w.fits (p j) → |p i-p j| < 2*e) :
      ∃ w : Row, w.peak x e ∧ ∀ i j, ¬ w.fits (p i) → ¬ w.fits (p j) → i = j := by
    refine ⟨w,peak,fun i j a b => by_contra fun ne => ?_⟩
    exact (close i j a b).not_ge (lo.trans (spaced i j ne (by linarith [bad i a]) (by linarith [bad j b])))
  by_cases near : x < e
  · let w : Row := ⟨fun b => if b then (1,1) else (0,1),1-2*e,
      by intro b; cases b <;> norm_num [square],by constructor <;> linarith⟩
    have bad (i) (no : ¬w.fits (p i)) : p i < 2*e := by
      by_contra! ge; apply no
      exact ⟨⟨false,by simp [w,pred]; linarith⟩,⟨true,by simp [w,pred]; linarith⟩⟩
    exact edge w (by intro b; cases b <;> simp [w,pred] <;> linarith) (fun i a => abs_le.mpr
      ⟨by linarith [hp i |>.1],by linarith [bad i a,hx.1]⟩) (fun i j a b => abs_lt.mpr
        ⟨by linarith [(hp i).1,bad j b],by linarith [(hp j).1,bad i a]⟩)
  by_cases far : 1-x < e
  · let w : Row := ⟨fun b => if b then (1,1) else (1,0),1-2*e,
      by intro b; cases b <;> norm_num [square],by constructor <;> linarith⟩
    have bad (i) (no : ¬w.fits (p i)) : 1-2*e < p i := by
      by_contra! le; apply no
      exact ⟨⟨false,by simpa [w,pred] using le⟩,⟨true,by simp [w,pred]; linarith⟩⟩
    exact edge w (by intro b; cases b <;> simp [w,pred] <;> linarith) (fun i a => abs_le.mpr
      ⟨by linarith [bad i a,hx.2],by linarith [(hp i).2]⟩) (fun i j a b => abs_lt.mpr
        ⟨by linarith [(hp j).2,bad i a],by linarith [(hp i).2,bad j b]⟩)
  obtain ⟨z,bound,atMost⟩ := shift p spaced pos
  obtain ⟨l,r⟩ := abs_le.mp bound
  have possible' : possible x e (x-z+h) (z-x+h) := by
    refine ⟨by linarith,by linarith,?_⟩
    have ratio : 8*e*M x ≤ 3*h := by
      unfold h width; linarith [mul_le_mul_of_nonneg_left (show M x ≤ K x from le_max_right _ _) he.le]
    linarith [mul_le_mul_of_nonneg_right ratio pos.le,
      mul_nonneg (show 0 ≤ h/2-(z-x) by linarith) (show 0 ≤ h/2+(z-x) by linarith)]
  obtain ⟨w,peak,good⟩ := realize he (le_of_not_gt near) (le_of_not_gt far) possible'
  have inside (i) (no : ¬ w.fits (p i)) : |p i-z| < h := by
    have out := mt (good (p i)) no
    push Not at out; exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact ⟨w,peak,fun i j a b => atMost i j (inside i a) (inside j b)⟩

/-- The strict excess gives an open cover, hence a finite panel. Every
subpanel of size at most n leaves one of the n+1 packed weights feasible. -/
theorem finite_lower {r : ℝ} (hr : 0 < r) (gt : e < r) (small : r ≤ 1/16)
    (hn : n*delta r ≤ coefficient) :
    ∃ (X : Type) (_ : Fintype X) (f : X → Row), Peaks f 0 1 e ∧
      ∀ I : Finset X, I.card ≤ n → ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ I, (f i).fits t := by
  classical
  obtain ⟨p,hp,sep⟩ := nodes hr hn
  choose f peak single using fun x : Set.Icc (0:ℝ) 1 => local_witness p hp hr small sep x.2
  let U (x : Set.Icc (0:ℝ) 1) := {t | ∀ b, (f x).y + e < pred ((f x).ends b) t}
  have op (x) : IsOpen (U x) := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (by unfold pred; fun_prop)
  obtain ⟨A,cover⟩ := isCompact_Icc.elim_finite_subcover U op (fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,fun b => (add_lt_add_right gt _).trans_le (peak ⟨x,hx⟩ b)⟩)
  refine ⟨↥A,inferInstance,fun i => f i.1,fun x hx => ?_,fun I sm => ?_⟩
  · obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cover hx)
    exact ⟨⟨i,hi⟩,fun b => (hit b).le⟩
  · by_contra! bad
    choose g mem err using fun j => bad (p j) (hp j)
    have inj : Function.Injective (fun j => (⟨g j,mem j⟩ : ↥I)) := by
      intro i j eq
      have same : g i = g j := congrArg Subtype.val eq
      exact single (g j).val i j (same ▸ err i) (err j)
    have count := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin,Fintype.card_coe] at count; omega

theorem lower (he : 0 < e) (se : e ≤ 1/32) :
    ∃ (X : Type) (_ : Fintype X) (f : X → Row), Peaks f 0 1 e ∧
      ∀ I : Finset X, I.card ≤ ⌊coefficient / delta (e+e^2)⌋₊ →
        ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ I, (f i).fits t := by
  have pos : 0 < delta (e+e^2) := by unfold delta; positivity
  have hc : 0 ≤ coefficient := by simpa [F_one] using F_mono (zero_le_one : (0:ℝ) ≤ 1)
  exact finite_lower (by positivity : 0 < e+e^2) (by nlinarith) (by nlinarith)
    ((le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hc pos.le)))

#print axioms local_witness
#print axioms finite_lower
#print axioms lower
end
end ObjectiveTransport.Envelope
