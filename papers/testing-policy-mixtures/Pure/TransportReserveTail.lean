import Pure.TransportDrift
import Pure.TransportMarkedReserve

/-! Lift the one-tick uncolored drift bound to the entire path of marked
reserves. The exposure selector need not be adapted or label-blind. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {M H : ℕ} {y : D → ℝ}

abbrev Full (D : Type) (M H : ℕ) := MarkedGrid D (M*H) H

def admissible (u : Full D M H) := clean (bits u true) (bits u false)

def current (u : Full D M H) (r : ℕ) (b : Bool) : Grid D (M*H) :=
  fun a i => alive (u (b,a,i)) r

def stock (u : Full D M H) (r : ℕ) := join (current u r true) (current u r false)

def thinned (M H : ℕ) (y : D → ℝ) (r : ℕ) (a : D) (i : Fin (M*H)) :=
  rates M H y a i * (min H r:ℕ) / (H:ℝ)

def pathScore (y : D → ℝ) (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ)
    (m : ℕ → Full D M H → G → ℝ) (j : ℕ) (u : Full D M H) :=
  numerator (thinned M H y (j+1)) V F (fun _ => m j u) (stock u (j+1))

omit [Fintype D] [DecidableEq D] in
theorem still_clean (u : Full D M H) (ok : admissible u) (r : ℕ) :
    clean (current u r true) (current u r false) := by
  intro a i e; apply ok a i; simp only [current,alive,Bool.and_eq_true] at e
  exact ⟨e.1.1,e.2.1⟩

omit [Fintype D] [DecidableEq D] in
theorem thin_valid (hh : 0 < H) (hy : ∀ a i, rates M H y a i ∈ Set.Icc (0:ℝ) 1)
    (r : ℕ) (a : D) (i : Fin (M*H)) : thinned M H y r a i ∈ Set.Icc (0:ℝ) 1 := by
  have b := hy a i
  unfold thinned; refine ⟨div_nonneg (mul_nonneg b.1 (by positivity)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_of_le_one_left (by positivity) b.2).trans (by exact_mod_cast min_le_left H r)

omit [Fintype D] [DecidableEq D] in
theorem thin_rate (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (y : D → ℝ) {r : ℕ} (hr : r ≤ H) (a : D) :
    2 * Slots.rate (thinned M H y r a) = ((r:ℝ)/M)*y a := by
  simp only [Slots.rate,thinned,rates,min_eq_right hr,sum_const,card_fin,nsmul_eq_mul,Nat.cast_mul]
  field_simp

omit [DecidableEq D] in
theorem thin_total (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D) {r : ℕ} (hr : r ≤ H) :
    Slots.totalRate (thinned M H y r) = ((r:ℝ)/M)/2 := by
  have e := sum_congr (s₁:=univ) rfl (fun a _ => thin_rate hm hh y hr a)
  rw [← mul_sum,← mul_sum,hy.2] at e
  unfold Slots.totalRate; linarith

/-- Bound a selector of the full mark sample by choosing a maximizer again
at each possible *uncolored* occupied grid. -/
theorem path_exponential (hh : 0 < H) (hy : ∀ a i, rates M H y a i ∈ Set.Icc (0:ℝ) 1)
    (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ) (m : ℕ → Full D M H → G → ℝ)
    (inc : ∀ i h, Monotone (fun z => F i z h)) (unit : ∀ i z h, |F i z h| ≤ 1)
    (j : ℕ) {t : ℝ} (tp : 0 ≤ t) (tu : t ≤ 1/2) :
    let p := thinned M H y (j+1)
    let C := 3280*√(Fintype.card G+2:ℝ)*√(Slots.totalRate p)
    avg (joint (markedLaw M H y)) (fun u => Slots.mark admissible u *
      exp (t*(pathScore y V F m j u-C))) ≤ exp (8*Slots.totalRate p*t^2) := by
  let p := thinned M H y (j+1)
  let C := 3280*√(Fintype.card G+2:ℝ)*√(Slots.totalRate p)
  let _ : Nonempty (Fin H) := ⟨⟨0,hh⟩⟩
  let S := fun x (u : Full D M H) => numerator p V F (fun _ => m j u) x
  choose best hb using fun x => exists_max_image univ (S x) univ_nonempty
  let z := fun x => m j (best x)
  let f := fun w h => if clean w h then exp (t*(numerator p V F z (join w h)-C)) else 0
  have l : joint (markedLaw M H y) ∈ stdSimplex ℝ _ := joint_mem fun _ => pair_mem (valid (hy _ _)) (uniform_mem hh)
  refine le_trans (b:=avg (joint (markedLaw M H y)) (fun u => f (current u (j+1) true) (current u (j+1) false))) (avg_le l ?_) ?_
  · intro u; by_cases ok : admissible u
    · simp only [Slots.mark,if_pos ok,one_mul,f,if_pos (still_clean u ok _),exp_le_exp]
      exact mul_le_mul_of_nonneg_left (sub_le_sub ((hb (stock u (j+1))).2 u (mem_univ u)) le_rfl) tp
    · simp only [Slots.mark,if_neg ok,zero_mul,f]; split <;> positivity
  · unfold markedLaw current
    rw [survivors hh (rates M H y) (j+1) f]
    exact exponential (thin_valid hh hy _) V F z inc unit tp tu

def center (G : Type) [Fintype G] := 3280*√(Fintype.card G+2:ℝ)

theorem path_tail (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ) (m : ℕ → Full D M H → G → ℝ)
    (inc : ∀ i h, Monotone (fun z => F i z h)) (unit : ∀ i z h, |F i z h| ≤ 1)
    {z : ℝ} (hz : 1 ≤ z) :
    avg (joint (markedLaw M H y)) (Slots.mark (fun u => admissible u ∧
      2*√((H:ℝ)/M)*(center G+6*√z+2) ≤ Slots.early M z (pathScore y V F m) H u)) ≤ exp (-z) := by
  have mp := zero_lt_one.trans_le hm
  have cp : 0 ≤ center G := by unfold center; positivity
  refine Slots.integrated (joint_mem (marked_mem hm hh hy)) H hh mp hz cp _ _ ?_
  intro j hj u hu
  have zp := zero_lt_one.trans_le hz
  have up := zp.trans_le hu
  have tp : 0 ≤ Slots.tilt z u := by unfold Slots.tilt; positivity
  have tu : Slots.tilt z u ≤ 1/2 := by
    unfold Slots.tilt; rw [div_le_iff₀ (by positivity)]; linarith only [sqrt_le_sqrt hu]
  have a := path_exponential hh (valid_rates hm hy H) V F m inc unit j tp tu
  dsimp only at a
  rw [thin_total hm hh hy (show j+1 ≤ H by omega),Nat.cast_add,Nat.cast_one] at a
  refine le_trans ?_ (a.trans ?_)
  · apply avg_le (joint_mem (marked_mem hm hh hy)); intro x
    have sp : 0 ≤ Slots.mark admissible x := by unfold Slots.mark; split <;> norm_num
    apply mul_le_mul_of_nonneg_left _ sp
    rw [exp_le_exp]; apply mul_le_mul_of_nonneg_left _ tp
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show u/2 ≤ u by linarith)) cp) _
  · rw [exp_le_exp]; change 8*(u/2)*Slots.tilt z u^2 ≤ 2*z
    unfold Slots.tilt; rw [div_pow,mul_pow,sq_sqrt zp.le,sq_sqrt up.le]; field_simp; linarith

#print axioms path_exponential
#print axioms path_tail
end
end TransportGame.Pool.Reserve
