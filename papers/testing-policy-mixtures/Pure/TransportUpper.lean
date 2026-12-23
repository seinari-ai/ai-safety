import Pure.TransportMoments
import Pure.TransportRegret
import Pure.TransportLower
import Pure.TransportRealize

/-! Sharp order for testing transport with unknown supplied channels.
One reset query per round, including all feedback for both learners. -/
namespace TransportGame
open Real Finset Controlled Controlled.Bandit Mirror
noncomputable section
variable {ε δ n : ℝ} {T : ℕ}

def rate (ε n : ℝ) := ε / (16 * n)

theorem rate_mem (he : 0 < ε) (hu : ε ≤ 1) (hn : 1 ≤ n) : rate ε n ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨div_pos he (by linarith),(div_le_iff₀ (by linarith : 0 < 16*n)).mpr (by linarith)⟩

theorem confidence {k : ℝ} (le : k ≤ n) (hn : 1 ≤ n)
    (he : 0 < ε) (hd : 0 < δ) (hv : δ ≤ 1/4)
    (budget : 1024*n*log (1/δ)/ε^2 ≤ T) :
    exp (rate ε n/3 * (2 * √k/rate ε √n + T * (k * rate ε n + rate ε √n * √k) - T*(7*ε/32))) ≤ δ := by
  have np : 0 < n := by linarith
  have sp := sqrt_pos_of_pos np
  have sn := sqrt_le_sqrt le
  have rp : 0 < rate ε n := div_pos he (by positivity)
  have rs : 0 < rate ε √n := div_pos he (by positivity)
  have margin : 2/3 ≤ log (1/δ) := by
    rw [one_div,log_inv]; linarith [log_le_sub_one_of_pos hd]
  have cost : 1024*n*log (1/δ) ≤ T*ε^2 := (div_le_iff₀ (by positivity)).mp budget
  apply (le_trans (b := exp (rate ε n/3 * (2 * √n/rate ε √n + T *
    (n * rate ε n + rate ε √n * √n) - T*(7*ε/32)))))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (add_le_add (div_le_div_of_nonneg_right (by linarith) rs.le)
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right le rp.le)
      (mul_le_mul_of_nonneg_left sn rs.le)) (by positivity))) _) (by positivity))
  rw [← le_log_iff_exp_le hd]
  have eq : rate ε n/3 * (2 * √n/rate ε √n + T * (n * rate ε n + rate ε √n * √n) - T*(7*ε/32)) =
      2/3 - T*ε^2/(512*n) := by
    unfold rate; field_simp; nlinarith [sq_sqrt np.le]
  rw [eq,sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < 512*n)]
  rw [one_div,log_inv] at cost margin
  linarith only [cost,mul_le_mul_of_nonneg_right margin np.le]

theorem tree_compare {Ω : Type} [Fintype Ω] {w : List Ω → Ω → ℝ}
    (hw : ∀ h, w h ∈ stdSimplex ℝ Ω) {f g : List Ω → ℝ} {a b : ℝ}
    (h : ∀ s, s.length = T → a + b * f s ≤ g s) :
    a + b * tree w f T [] ≤ tree w g T [] := by
  suffices v : ∀ k s, k + s.length = T → a + b * tree w f k s ≤ tree w g k s from v T [] (by simp)
  intro k; induction k with
  | zero => intro s hs; exact h s (by simpa using hs)
  | succ k ih =>
    intro s hs
    have v := sum_le_sum (s := univ) fun o _ => mul_le_mul_of_nonneg_left
      (ih (o::s) (by simp only [List.length_cons]; omega)) ((hw s).1 o)
    simpa only [tree,mul_add,sum_add_distrib,mul_left_comm (w s _) b,← mul_sum,← sum_mul,
      (hw s).2,one_mul] using v

theorem total_le {Ω : Type} {f g : List Ω → Ω → ℝ} {a b : ℝ}
    (h : ∀ s o, a + b * f s o ≤ g s o) (s : List Ω) :
    (s.length : ℝ) * a + b * total f s ≤ total g s := by
  induction s with
  | nil => simp [total]
  | cons o s ih => simp only [total,List.length_cons,Nat.cast_succ]; linarith [h s o]

variable {X G : Type} [Fintype X] [Fintype G] [Nonempty X] [Nonempty G]

/-- N is the larger action count. Both sides are sampled from the same bit. -/
def size (X G : Type) [Fintype X] [Fintype G] : ℝ := max (2*Fintype.card X : ℝ) (Fintype.card G : ℝ)

theorem sample_upper (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hv : δ ≤ 1/4)
    (budget : 1024*size X G*log (1/δ)/ε^2 ≤ T) :
    ∃ e : Experiment (X × Option G) Bool T, Solves (bounded e) ε δ T := by
  let N := size X G
  have cg : (Fintype.card G : ℝ) ≤ N := le_max_right _ _
  have cx : (Fintype.card (X × Bool) : ℝ) ≤ N := by
    simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,mul_comm (Fintype.card X:ℝ)]
    exact le_max_left _ _
  have hn : 1 ≤ N := le_trans (by exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)) cg
  let η := rate ε √N
  let γ := rate ε N
  have er : η ∈ Set.Ioc (0:ℝ) 1 := rate_mem he hu (by simpa using sqrt_le_sqrt hn)
  have gr : γ ∈ Set.Ioc (0:ℝ) 1 := rate_mem he hu hn
  let p := policy η γ (fun o : Turn X G => o.2.1) (fun _ => Z)
  let q := policy η γ (fun o : Turn X G => o.1) (fun _ o => 1-Z o)
  have hp (h) : p h ∈ stdSimplex ℝ G := (policy_mem _ _ _ _ h).1
  have hq (h) : q h ∈ stdSimplex ℝ (X × Bool) := (policy_mem _ _ _ _ h).1
  let z := total (fun (_ : List (Turn X G)) o => Z o)
  let cut := (T:ℝ) * (1/2+7*ε/32)
  let f := fun h => decide (z h < cut)
  obtain ⟨e,realized⟩ := realize T p q hp hq f
  refine ⟨e,?_,?_⟩
  · intro K y v fit
    refine ⟨bounded_converges e _,(realized K y).1.le,?_⟩
    change 1-δ ≤ report e (law K y)
    rw [(realized K y).2]
    have hw := play_mem K y p q hp hq v
    obtain ⟨u,hu,good⟩ := col_strategy K y q hq fit
    have tail := (regret_tail (R := T*(7*ε/32)) T _ (fun o : Turn X G => o.2.1) (fun _ => Z) _ u hw
      (fun _ o => by unfold Z; split <;> constructor <;> norm_num) (colMean_mem K y q hq v)
      hu er gr (col_moment K y p q)).trans (confidence cg hn he hd hv budget)
    rw [sub_le_comm]
    apply le_trans _ tail
    rw [sub_eq_add_neg,← neg_one_mul]
    apply tree_compare hw
    intro s hs
    have b := total_le (f := fun _ o => Z o) (g := fun h o => Z o - ∑ i, u i * colMean K y q h i)
      (a := -(1/2)) (b := 1) (fun h _ => by linarith [good h]) s
    rw [hs] at b
    simp only [f,decide_eq_true_eq]
    unfold z cut; split_ifs <;> linarith
  · intro K y v far
    refine ⟨bounded_converges e _,(realized K y).1.le,?_⟩
    change report e (law K y) ≤ δ
    rw [(realized K y).2]
    have hw := play_mem K y p q hp hq v
    obtain ⟨u,hu,good⟩ := row_strategy K y p hp far (show 7*ε/8 < ε by linarith)
    have tail := (regret_tail (R := T*(7*ε/32)) T _ (fun o : Turn X G => o.1) (fun _ o => 1-Z o) _ u hw
      (fun _ o => by unfold Z; split <;> constructor <;> norm_num) (rowMean_mem K y p hp v)
      hu er gr (row_moment K y p q)).trans (confidence cx hn he hd hv budget)
    apply le_trans _ tail
    rw [← one_mul (tree _ _ T []),← zero_add (1 * _)]
    apply tree_compare hw
    intro s hs
    have b := total_le (f := fun _ o => Z o) (g := fun h o => 1-Z o - ∑ i, u i * rowMean K y p h i)
      (a := 1-(1-7*ε/8)/2) (b := -1) (fun h _ => by linarith [good h]) s
    rw [hs] at b
    simp only [f,decide_eq_true_eq]
    unfold z cut; split_ifs <;> linarith

#print axioms sample_upper
end
end TransportGame
