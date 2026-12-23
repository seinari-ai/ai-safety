import Pure.ControlledBandit
import Pure.TransportGame

/-! Testing membership with unknown supplied channels. The same null charges
both live and supplied cells in every row; a second base charges every goal.
Both comparisons have exactly the same per-query KL. -/
namespace TransportGame
open Controlled Controlled.Bandit Controlled.Coin Real Finset
noncomputable section
variable {X G : Type} [Fintype X] [Fintype G] [Nonempty X] [Nonempty G]
  {ε δ B : ℝ} {e : Audit (X × Option G)}

/-- Acceptance means a common mixture fits. The budget is in worst-case
expected reset queries. The test need not stop off the promise. -/
structure Solves (e : Audit (X × Option G)) (ε δ B : ℝ) : Prop where
  yes : ∀ K y, Valid K y → Fits K y → e.Converges (law K y) ∧
    e.expected (law K y) ≤ B ∧ 1-δ ≤ e.accept (law K y)
  no : ∀ K y, Valid K y → Far K y ε → e.Converges (law K y) ∧
    e.expected (law K y) ≤ B ∧ e.accept (law K y) ≤ δ

def price (ε : ℝ) := kl (1/2) (1/2+ε)

omit [Fintype X] [Fintype G] [Nonempty X] [Nonempty G] in
theorem price_bounds (he : 0 < ε) (hu : ε ≤ 1/4) :
    price ε = -log (1-4*ε^2)/2 ∧ 0 ≤ price ε ∧ price ε ≤ 8/3*ε^2 := by
  have g : 3/4 ≤ 1-4*ε^2 := by nlinarith
  have gp : 0 < 1-4*ε^2 := by linarith
  have u : 0 < 1/2-ε := by linarith
  have a : 0 < 1/2+ε := by linarith
  have eq : price ε = log ((1-4*ε^2)⁻¹)/2 := by
    unfold price kl
    rw [show 1-(1/2:ℝ) = 1/2 by norm_num,show 1-(1/2+ε) = 1/2-ε by ring]
    rw [← mul_add,← log_mul (by positivity) (by positivity)]
    rw [show (1/2)/(1/2+ε)*((1/2)/(1/2-ε)) = (1-4*ε^2)⁻¹ by
      rw [div_mul_div_comm,← one_div,div_eq_div_iff (mul_pos a u).ne' gp.ne']; ring]; ring
  rw [eq]
  refine ⟨by rw [log_inv],div_nonneg (log_nonneg ((one_le_inv₀ gp).mpr (by nlinarith))) (by norm_num),?_⟩
  have t := log_le_sub_one_of_pos (inv_pos.mpr gp)
  have b : (1-4*ε^2)⁻¹ ≤ 1+16/3*ε^2 := by
    rw [inv_le_iff_one_le_mul₀ gp]; nlinarith [mul_le_mul_of_nonneg_right g (sq_nonneg ε)]
  linarith

theorem confidence_bound (hd : 0 < δ) (hu : δ ≤ 1/4) :
    log (1/δ)/4 ≤ confidence δ := by
  have r : 1 ≤ (1-δ)/δ := (one_le_div hd).mpr (by linarith)
  have p : 0 < (1-δ)/δ := by linarith
  have u : 1/δ ≤ ((1-δ)/δ)^2 := by field_simp; nlinarith
  have h := log_le_log (one_div_pos.mpr hd) u
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold confidence
  nlinarith [mul_le_mul_of_nonneg_right hu (log_nonneg r)]

private theorem fair : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
private theorem raised (he : 0 < ε) (hu : ε ≤ 1/4) : 1/2+ε ∈ Set.Ioo (0:ℝ) 1 := by
  constructor <;> linarith

private theorem same {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : kl p p = 0 := by
  simp [kl,div_self hp.1.ne',div_self (sub_pos.mpr hp.2).ne']

private theorem spike {I : Type} [Fintype I] [DecidableEq I] (a : I) (ε : ℝ) :
    ∑ i, kl (1/2) (if a = i then 1/2+ε else 1/2) = price ε := by
  rw [sum_eq_single a]
  · simp [price]
  · intro i _ h; rw [if_neg (Ne.symm h),same fair]
  · simp

omit [Fintype X] [Nonempty X] in
private theorem constant (z : ℝ) : Fits (fun _ : G => fun _ : X => z) (fun _ => z) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty G›
  exact ⟨fun g => if g = i then 1 else 0,⟨by intro g; dsimp; split <;> norm_num,by simp⟩,by simp⟩

omit [Nonempty X] in
/-- Two disjoint blocks of observations per row, sharing one null. -/
theorem rows (h : Solves e ε δ B) (he : 0 < ε) (hu : ε ≤ 1/4) (hd : 0 < δ) (hv : δ ≤ 1/2) :
    2*Fintype.card X*confidence δ ≤ e.expected (fun _ => 1/2) * price ε ∧
    e.expected (fun _ => 1/2) ≤ B := by
  classical
  let K (i : X × Bool) (_ : G) (x : X) : ℝ := if (x,true) = i then 1/2+ε else 1/2
  let y (i : X × Bool) (x : X) : ℝ := if (x,false) = i then 1/2+ε else 1/2
  have pos (i) (a) : law (K i) (y i) a ∈ Set.Ioo (0:ℝ) 1 := by
    rcases a with ⟨x,_|g⟩ <;> simp only [law,K,y] <;> split <;> first | exact fair | exact raised he hu
  have bad (i) : Far (K i) (y i) ε := by
    intro p hp; refine ⟨i.1,?_⟩
    rcases i with ⟨x,_|_⟩ <;> simp [K,y,← sum_mul,hp.2,abs_of_pos he,abs_of_neg (neg_neg_of_pos he)]
  have v (i) := h.no _ _ (fun a => Set.Ioo_subset_Icc_self (pos i a)) (bad i)
  have z := h.yes _ _ (by rintro ⟨x,_|g⟩ <;> exact Set.Ioo_subset_Icc_self fair) (constant (G := G) (X := X) (1/2))
  rw [show law (fun _ : G => fun _ : X => (1/2:ℝ)) (fun _ => 1/2) = (fun _ => 1/2) by
    funext a; rcases a with ⟨x,_|g⟩ <;> rfl] at z
  have charge (a : X × Option G) : ∑ i, kl (1/2) (law (K i) (y i) a) ≤ price ε := by
    rcases a with ⟨x,_|g⟩
    · exact (spike (x,false) ε).le
    · exact (spike (x,true) ε).le
  have b := lower e z.1 (fun i => (v i).1) (fun _ => fair) pos charge hd hv
    (.inl ⟨z.2.2,fun i => (v i).2.2⟩)
  refine ⟨?_,z.2.1⟩
  simpa [Fintype.card_prod,mul_comm] using b

omit [Fintype X] [Nonempty G] in
/-- The rejection base has fair supplied cells and a raised live channel.
One raised column suffices to fit. All goals must be inspected. -/
theorem goals (h : Solves e ε δ B) (he : 0 < ε) (hu : ε ≤ 1/4) (hd : 0 < δ) (hv : δ ≤ 1/2) :
    let p := law (fun _ : G => fun _ : X => 1/2) (fun _ => 1/2+ε)
    Fintype.card G*confidence δ ≤ e.expected p * price ε ∧ e.expected p ≤ B := by
  classical
  let K (i g : G) (_ : X) : ℝ := if g = i then 1/2+ε else 1/2
  let y (_ : X) := 1/2+ε
  let L (_ : G) (_ : X) : ℝ := 1/2
  have pos (i) (a) : law (K i) y a ∈ Set.Ioo (0:ℝ) 1 := by
    rcases a with ⟨x,_|g⟩
    · exact raised he hu
    · simp only [law,K]; split <;> first | exact fair | exact raised he hu
  have ok (i) : Fits (K i) y := by
    refine ⟨fun g => if g = i then 1 else 0,⟨by intro g; dsimp; split <;> norm_num,by simp⟩,?_⟩
    intro x; rw [sum_eq_single i]
    · simp [K,y]
    · intro g _ h; simp [h]
    · simp
  have v (i) := h.yes _ _ (fun a => Set.Ioo_subset_Icc_self (pos i a)) (ok i)
  have pos' (a) : law L y a ∈ Set.Ioo (0:ℝ) 1 := by
    rcases a with ⟨x,_|g⟩; exact raised he hu; exact fair
  have bad : Far L y ε := by
    intro p hp; obtain ⟨i⟩ := ‹Nonempty X›
    exact ⟨i,by simp [L,y,← sum_mul,hp.2,abs_of_pos he]⟩
  have z := h.no _ _ (fun a => Set.Ioo_subset_Icc_self (pos' a)) bad
  have charge (a : X × Option G) : ∑ i, kl (law L y a) (law (K i) y a) ≤ price ε := by
    rcases a with ⟨x,_|g⟩
    · simp only [law,y,same (raised he hu),sum_const_zero]; exact (price_bounds he hu).2.1
    · exact (spike g ε).le
  exact ⟨lower e z.1 (fun i => (v i).1) pos' pos charge hd hv (.inr ⟨z.2.2,fun i => (v i).2.2⟩),z.2.1⟩

/-- With m rows and K supplied goals, every randomized adaptive test costs
at least (m+K) log(1/δ)/(16 ε²) in worst-case expected calls. -/
theorem sample_lower (h : Solves e ε δ B) (he : 0 < ε) (hu : ε ≤ 1/4) (hd : 0 < δ) (hv : δ ≤ 1/4) :
    ((Fintype.card X:ℝ)+Fintype.card G) * log (1/δ) / (16*ε^2) ≤ B := by
  have hδ : δ ≤ 1/2 := by linarith
  obtain ⟨u,v⟩ := rows h he hu hd hδ
  obtain ⟨w,z⟩ := goals h he hu hd hδ
  obtain ⟨_,nn,up⟩ := price_bounds he hu
  have i := u.trans (mul_le_mul_of_nonneg_right v nn)
  have j := w.trans (mul_le_mul_of_nonneg_right z nn)
  have a := confidence_bound hd hv
  have bn : 0 ≤ B := by
    by_contra! neg
    have l : 0 < log (1/δ) := log_pos ((one_lt_div hd).mpr (by linarith))
    exact (mul_pos (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card G:ℝ))
      (show 0 < confidence δ by linarith)).not_ge (j.trans (mul_nonpos_of_nonpos_of_nonneg neg.le nn))
  rw [div_le_iff₀ (by positivity : 0 < 16*ε^2)]
  linarith only [i,j,mul_le_mul_of_nonneg_left up bn,
    mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (Fintype.card X:ℝ)+Fintype.card G)]

#print axioms rows
#print axioms goals
#print axioms sample_lower
end
end TransportGame
