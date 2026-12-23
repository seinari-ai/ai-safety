import Goodhart.Shape

/-! Sharp variation transfer for finite Gibbs laws with arbitrary real spacings.
The derivative ratio drops one rank. Its weights are the old masses times score gaps. -/
noncomputable section
namespace Goodhart.Shape
open Filter Topology Real Finset Set
variable {n k : ℕ} {b : Bool}

def ratio (s w r : Fin n → ℝ) (t : ℝ) := poly s (w*r) t / poly s w t

lemma poly_pos (s : Fin (n+1) → ℝ) {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 < w i) (t : ℝ) :
    0 < poly s w t := sum_pos (fun i _ => mul_pos (hw i) (exp_pos _)) univ_nonempty

lemma ratio_shift (s w r : Fin (n+1) → ℝ) : ratio s w r = ratio (shift s) w r := by
  funext t
  rw [ratio,ratio,poly_shift,poly_shift,mul_div_mul_left _ _ (exp_pos _).ne']

lemma ratio_lim {s w : Fin (n+1) → ℝ} (r : Fin (n+1) → ℝ) (hs : StrictMono s)
    (hw : ∀ i, 0 < w i) : Tendsto (ratio s w r) atBot (𝓝 (r 0)) := by
  rw [ratio_shift]
  simpa [Pi.mul_apply,(hw 0).ne'] using! (poly_lim hs (w*r)).div (poly_lim hs w) (hw 0).ne'

lemma ratio_diff (s r : Fin (n+1) → ℝ) {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 < w i) :
    Differentiable ℝ (ratio s w r) := by
  rw [ratio_shift]
  intro t
  exact ((poly_deriv s (w*r) t).fun_div (poly_deriv s w t) (poly_pos _ hw t).ne').differentiableAt

/-- A/B has derivative B'/B² times H; H' is B times the derivative of A'/B'. -/
private lemma reduce {A B C D : ℝ → ℝ} (ha : ∀ t, HasDerivAt A (C t) t)
    (hb : ∀ t, HasDerivAt B (D t) t) (hb' : ∀ t, 0 < B t) (hd : ∀ t, 0 < D t)
    (hf : Differentiable ℝ (fun t => C t / D t)) :
    let F := fun t => C t / D t
    let H := fun t => B t * F t - A t
    (∀ t, HasDerivAt H (B t * deriv F t) t) ∧
    (∀ t, deriv (fun t => A t / B t) t = D t / B t^2 * H t) := by
  intro F H
  constructor
  · intro t
    have e : D t * F t = C t := mul_div_cancel₀ _ (hd t).ne'
    have h := ((hb t).fun_mul (hf t).hasDerivAt).fun_sub (ha t)
    change HasDerivAt H (D t * F t + B t * deriv F t - C t) t at h
    rwa [e,add_sub_cancel_left] at h
  · intro t
    rw [((ha t).fun_div (hb t) (hb' t).ne').deriv]
    unfold H F
    have h₁ := (hb' t).ne'; have h₂ := (hd t).ne'
    field_simp

theorem ratio_transfer (s w r : Fin (n+1) → ℝ) (hs : StrictMono s) (hw : ∀ i, 0 < w i)
    (h : Occurs (deriv (ratio s w r)) b k) : Occurs (delta r) b k := by
  induction n generalizing b k with
  | zero =>
    have e : ratio s w r = fun _ => r 0 := by
      funext t
      simp [ratio,poly,Pi.mul_apply]
      field_simp [(hw 0).ne', (exp_pos (t * s 0)).ne']
    obtain ⟨_,hx⟩ := h
    have he := hx.first
    cases b <;> simp [e,Signed] at he
  | succ n ih =>
    let R := fun i : Fin (n+1) => r i.succ
    let B := poly (shift s) w
    let A := poly (shift s) (w*r)
    let D := poly (rest s) (drop s w)
    let F := ratio (rest s) (drop s w) R
    let H := fun t => B t * F t - A t
    have hp : ∀ i, 0 < drop s w i := fun i => mul_pos (hw _) (gap_pos hs i)
    have hb : ∀ t, 0 < B t := poly_pos _ hw
    have hd : ∀ t, 0 < D t := poly_pos _ hp
    have e : drop s (w*r) = drop s w * R := by
      funext i; simp [drop,R]; ring
    have ha := poly_deriv s (w*r)
    rw [e] at ha
    obtain ⟨hh,he⟩ := reduce ha (poly_deriv s w) hb hd (ratio_diff _ R hp)
    have hl : Tendsto H atBot (𝓝 (w 0 * delta r 0)) := by
      have l := ((poly_lim hs w).mul (ratio_lim R (rest_mono hs) hp)).sub (poly_lim hs (w*r))
      rw [show w 0 * R 0 - (w*r) 0 = w 0 * delta r 0 by rw [delta,mul_sub]; rfl] at l
      exact l
    refine peel (H := H) (G := deriv F) hh hb (hw 0) hl ?_ ?_
    · intro a m h'
      exact ih _ _ R (rest_mono hs) hp h'
    · rw [ratio_shift] at h
      apply h.map (t := id) strictMono_id
      intro t a ht
      have ht' : deriv (ratio (shift s) w r) t = D t / B t^2 * H t := he t
      rw [ht'] at ht
      exact (signed_mul (div_pos (hd t) (sq_pos_of_pos (hb t)))).mp ht

lemma curve_eq (q : Reference (Fin (n+1))) (s r : Fin (n+1) → ℝ) :
    q.curve s r = ratio s q.p r := by
  funext t
  simp only [Reference.curve, dot, Reference.gibbs, Reference.Z, ratio, poly, Pi.mul_apply,
    div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- The orientation and length of every alternating derivative word are inherited
from the adjacent conditional reward differences. -/
theorem gibbs_transfer (q : Reference (Fin (n+1))) (s r : Fin (n+1) → ℝ) (hs : StrictMono s)
    (h : Occurs (deriv (q.curve s r)) b k) : Occurs (delta r) b k := by
  rw [curve_eq] at h
  exact ratio_transfer _ _ _ hs q.pos h

def slope (q : Reference (Fin (n+1))) (s r : Fin (n+1) → ℝ) (x : Ioi (0:ℝ)) :=
  deriv (q.curve s r) x.val

/-- A single full-support reference realizes *all* permitted patterns at positive
pressures. This existential converse is uniform over score spacings. -/
theorem gibbs_sharp (s r : Fin (n+1) → ℝ) (hs : StrictMono s) :
    ∃ q : Reference (Fin (n+1)), ∀ a m, Occurs (slope q s r) a m ↔ Occurs (delta r) a m := by
  let u := fun i => s i - s 0 + 1
  have hu : StrictMono u := fun _ _ h => by unfold u; linarith [hs h]
  have hp (i) : 0 < u i := by unfold u; linarith [hs.monotone (Fin.zero_le i)]
  obtain ⟨q,t,ht,ht₀,h⟩ := Reversals.arbitrary_reversals u r hu hp
  have eq : q.curve u r = q.curve s r := by
    rw [curve_eq,curve_eq,ratio_shift u,ratio_shift s]
    have he : shift u = shift s := by funext i; unfold shift u; ring
    rw [he]
  rw [eq] at h
  choose z hz hz' using fun i : Fin n => h _ _ (Fin.castSucc_lt_succ (i := i))
  let p := fun i => (⟨z i,(ht₀ _).trans (hz i).1⟩ : Ioi (0:ℝ))
  have hm : StrictMono p := fun i j hij => show z i < z j from
    (hz i).2.trans_le ((ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hz j).1.le)
  refine ⟨q,fun a m => ⟨fun ho => gibbs_transfer q s r hs
    (ho.map (t := Subtype.val) (fun _ _ e => e) (fun _ _ e => e)),fun ho => ho.map hm ?_⟩⟩
  rintro i (_|_) hi
  · exact (hz' i).2 (sub_neg.mp hi)
  · exact (hz' i).1 (sub_pos.mp hi)

end Goodhart.Shape
