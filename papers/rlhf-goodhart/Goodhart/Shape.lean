import Goodhart.Reversals

/-! Alternating strict signs, with zeros deleted. The transfer lemma keeps the initial
sign, so it distinguishes a hill from a valley. -/
noncomputable section
namespace Goodhart.Shape
open Filter Topology Real Finset Set

def Signed (b : Bool) (x : ℝ) : Prop := if b then 0 < x else x < 0

lemma signed_mul {b : Bool} {x y : ℝ} (h : 0 < x) : Signed b (x*y) ↔ Signed b y := by
  cases b
  · simpa [Signed] using (mul_lt_mul_iff_right₀ h (b := y) (c := 0))
  · exact mul_pos_iff_of_pos_left h

variable {I J : Type} [LinearOrder I] [LinearOrder J]

/-- `k` changes, starting at `x`, initially positive if `b`. -/
inductive Chain (f : I → ℝ) : I → Bool → ℕ → Prop where
  | single {x b} : Signed b (f x) → Chain f x b 0
  | step {x y b k} : Signed b (f x) → x < y → Chain f y (!b) k → Chain f x b (k+1)

def Occurs (f : I → ℝ) (b : Bool) (k : ℕ) := ∃ x, Chain f x b k

def AtMost (f : I → ℝ) (k : ℕ) := ∀ b, ¬ Occurs f b (k+1)

def SinglePeak (f : I → ℝ) := ¬ Occurs f false 1

variable {f : I → ℝ} {g : J → ℝ} {x : I} {b : Bool} {k n : ℕ}

lemma Chain.first (h : Chain f x b k) : Signed b (f x) := by cases h <;> assumption

lemma Chain.map (h : Chain f x b k) {t : I → J} (ht : StrictMono t)
    (hs : ∀ i a, Signed a (f i) → Signed a (g (t i))) : Chain g (t x) b k := by
  induction h with
  | single e => exact .single (hs _ _ e)
  | step e l _ ih => exact .step (hs _ _ e) (ht l) ih

lemma Occurs.map (h : Occurs f b k) {t : I → J} (ht : StrictMono t)
    (hs : ∀ i a, Signed a (f i) → Signed a (g (t i))) : Occurs g b k := by
  obtain ⟨i,hi⟩ := h
  exact ⟨_,hi.map ht hs⟩

def delta (r : Fin (n+1) → ℝ) (i : Fin n) := r i.succ - r i.castSucc

section Peel
variable {H G v : ℝ → ℝ} (hd : ∀ t, HasDerivAt H (v t * G t) t) (hv : ∀ t, 0 < v t)
include hd hv

private lemma between {x y : ℝ} (hxy : x < y) (hs : Signed b (H y - H x)) :
    ∃ z ∈ Ioo x y, Signed b (G z) := by
  have diff : Differentiable ℝ H := fun t => (hd t).differentiableAt
  obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope H hxy diff.continuous.continuousOn diff.differentiableOn
  refine ⟨z,hz,(signed_mul (hv z)).mp ?_⟩
  rw [← (hd z).deriv,e,div_eq_inv_mul]
  exact (signed_mul (inv_pos.mpr (sub_pos.mpr hxy))).mpr hs

private lemma crossed {x y : ℝ} (hxy : x < y) (hs : Signed b (H y - H x))
    (h : Chain H y b k) : ∃ z ∈ Ioo x y, Chain G z b k := by
  induction h generalizing x with
  | single _ =>
    obtain ⟨z,hz,h⟩ := between hd hv hxy hs
    exact ⟨z,hz,.single h⟩
  | @step y w a m hy hw h ih =>
    obtain ⟨z,hz,hz'⟩ := between hd hv hxy hs
    have h' := h.first
    obtain ⟨u,hu,hu'⟩ := ih hw (by cases a <;> simp [Signed] at * <;> linarith)
    exact ⟨z,hz,.step hz' (hz.2.trans hu.1) hu'⟩

/-- Dropping the first level costs the first sign exactly when the left endpoint
already supplies it. If the endpoint is zero we keep the entire word. -/
theorem peel {d : Fin (n+1) → ℝ} {w : ℝ} (hw : 0 < w)
    (lim : Tendsto H atBot (𝓝 (w * d 0)))
    (tail : ∀ a m, Occurs G a m → Occurs (fun i : Fin n => d i.succ) a m)
    (h : Occurs H b k) : Occurs d b k := by
  obtain ⟨x,hx⟩ := h
  by_cases h₀ : Signed b (d 0)
  · cases hx with
    | single _ => exact ⟨_,.single h₀⟩
    | @step x y a m hx hy h =>
      have h' := h.first
      obtain ⟨z,_,hz⟩ := crossed hd hv hy (by cases b <;> simp [Signed] at * <;> linarith) h
      obtain ⟨i,hi⟩ := tail _ _ ⟨z,hz⟩
      exact ⟨0,.step h₀ (Fin.succ_pos i) (hi.map Fin.strictMono_succ (fun _ _ e => e))⟩
  · have hbad := mt (signed_mul hw).mp h₀
    have hgood := hx.first
    have he : ∀ᶠ y in atBot, Signed b (H x - H y) := by
      cases b <;> simp [Signed] at hbad hgood
      · simpa [Signed] using lim.eventually_const_lt (hgood.trans_le hbad)
      · simpa [Signed] using lim.eventually_lt_const (hbad.trans_lt hgood)
    obtain ⟨y,hy,hy'⟩ := ((eventually_lt_atBot x).and he).exists
    obtain ⟨z,_,hz⟩ := crossed hd hv hy hy' hx
    exact (tail _ _ ⟨z,hz⟩).map Fin.strictMono_succ (fun _ _ e => e)
end Peel

/-- Finite Laplace sum, allowing signed weights. -/
def poly (s w : Fin n → ℝ) (t : ℝ) := ∑ i, w i * exp (t * s i)

def shift (s : Fin (n+1) → ℝ) (i : Fin (n+1)) := s i - s 0

def drop (s w : Fin (n+1) → ℝ) (i : Fin n) := w i.succ * shift s i.succ

def rest (s : Fin (n+1) → ℝ) (i : Fin n) := shift s i.succ

lemma rest_mono {s : Fin (n+1) → ℝ} (hs : StrictMono s) : StrictMono (rest s) :=
  fun _ _ h => sub_lt_sub_right (hs (Fin.strictMono_succ h)) _

lemma gap_pos {s : Fin (n+1) → ℝ} (hs : StrictMono s) (i : Fin n) : 0 < shift s i.succ :=
  sub_pos.mpr (hs (Fin.succ_pos _))

lemma poly_shift (s w : Fin (n+1) → ℝ) (t : ℝ) :
    poly (shift s) w t = exp (-(t*s 0)) * poly s w t := by
  simp only [poly,mul_sum,shift,mul_sub]
  exact sum_congr rfl fun _ _ => by rw [sub_eq_add_neg,exp_add]; ring

lemma poly_lim {s : Fin (n+1) → ℝ} (hs : StrictMono s) (w : Fin (n+1) → ℝ) :
    Tendsto (poly (shift s) w) atBot (𝓝 (w 0)) := by
  have h (i : Fin n) : Tendsto (fun t => w i.succ * exp (t * shift s i.succ)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (gap_pos hs i))).const_mul (w i.succ)
  unfold poly
  simpa [Fin.sum_univ_succ,shift] using
    (tendsto_const_nhds (x := w 0)).add (tendsto_finsetSum univ fun i _ => h i)

lemma poly_deriv (s w : Fin (n+1) → ℝ) (t : ℝ) :
    HasDerivAt (poly (shift s) w) (poly (rest s) (drop s w) t) t := by
  have h := HasDerivAt.fun_sum (u := univ) fun (i : Fin (n+1)) _ =>
    (((hasDerivAt_id' t).mul_const (shift s i)).exp.const_mul (w i))
  convert h using 1 <;> try rfl
  unfold poly
  rw [Fin.sum_univ_succ (fun i => w i * _)]
  simp only [shift,sub_self,mul_zero,zero_add,rest,drop]
  exact sum_congr rfl fun _ _ => by ring

/-- Ordered exponential sums diminish oriented sign patterns. -/
theorem poly_transfer (s w : Fin n → ℝ) (hs : StrictMono s) (h : Occurs (poly s w) b k) :
    Occurs w b k := by
  induction n generalizing b k with
  | zero =>
    obtain ⟨_,hx⟩ := h
    have he := hx.first
    cases b <;> simp [Signed,poly] at he
  | succ n ih =>
    refine peel (G := poly (rest s) (drop s w)) (v := fun _ => 1)
      (fun t => by rw [one_mul]; exact poly_deriv s w t) (fun _ => one_pos) one_pos
      (by rw [one_mul]; exact poly_lim hs w) ?_ ?_
    · intro a m e
      apply (ih _ _ (rest_mono hs) e).map (t := id) strictMono_id
      intro i c hi
      rw [drop,mul_comm] at hi
      exact (signed_mul (gap_pos hs i)).mp hi
    · exact h.map (t := id) strictMono_id fun i a hi => by
        rw [id,poly_shift]; exact (signed_mul (exp_pos _)).mpr hi

end Goodhart.Shape
