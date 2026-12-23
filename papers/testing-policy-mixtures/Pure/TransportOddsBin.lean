import Pure.TransportOdds

/-! Each bin has a neutral heavy law or a signed light law. Its mixed
null-minus-alternative density is a rank-one tensor, so a single
one-stream weighted square contrast controls the entire pair. -/
namespace TransportGame.Pool.Odds
open Finset Real Tape
open scoped Classical
noncomputable section
variable {s t ε α : ℝ} {n r : ℕ}

abbrev Reads (n : ℕ) := Fin n → Option Bool

def bias (s e : ℝ) (b : Bool) := s*(1 + if b then e else -e)/2

theorem bias_sum (s e : ℝ) : bias s e true + bias s e false = s := by simp [bias]; ring

def prior (α : ℝ) : Option Bool → ℝ
  | none => α
  | some _ => (1-α)/2

def bin (s t ε : ℝ) (flip : Bool) : Option Bool → Bool → ℝ
  | none => bias t 0
  | some b => bias s (if b = flip then 3*ε else -(3*ε))

theorem prior_mem (a : 0 < α) (b : α ≤ 1) : prior α ∈ stdSimplex ℝ (Option Bool) := by
  refine ⟨?_,?_⟩
  · rintro (_|x) <;> simp only [prior] <;> linarith
  · rw [Fintype.sum_option,Fintype.sum_bool]; simp only [prior]; ring

theorem bin_third (hs : 0 < s) (ht : 0 < t) (he : 0 < ε) (le : ε ≤ 1/3) (b : Bool)
    (i : Option Bool) (u : Bool) : 0 ≤ bin s t ε b i u := by
  cases i <;> simp only [bin,bias] <;> apply div_nonneg _ (by norm_num) <;>
    apply mul_nonneg (by positivity) <;> split_ifs <;> linarith

theorem bin_nn (hs : 0 < s) (ht : 0 < t) (he : 0 < ε) (le : ε ≤ 1/4) (b : Bool)
    (i : Option Bool) (u : Bool) : 0 ≤ bin s t ε b i u := by
  exact bin_third hs ht he (by linarith) b i u

def reads (s e : ℝ) (n : ℕ) := iid (flag (bias s e)) n

theorem heavy_pos (ht : 0 < t) (u : Reads n) : 0 < reads t 0 n u := by
  unfold reads iid; apply pos_joint (q := flag (bias t 0)); rintro (_|b) <;> simp only [flag,bias,neg_zero,ite_self] <;> positivity

def law (s t ε α : ℝ) (n r : ℕ) (b : Bool) (x : Reads n × Reads r) :=
  avg (prior α) fun i => pair (iid (flag (bin s t ε false i)) n) (iid (flag (bin s t ε b i)) r) x

theorem law_eq (s t ε α : ℝ) (n r : ℕ) (b : Bool) (x : Reads n × Reads r) :
    law s t ε α n r b x = α*(reads t 0 n x.1 * reads t 0 r x.2) + (1-α)/2 *
    (reads s (3*ε) n x.1 * reads s (if b then -(3*ε) else 3*ε) r x.2 +
      reads s (-(3*ε)) n x.1 * reads s (if b then 3*ε else -(3*ε)) r x.2) := by
  unfold law avg; rw [Fintype.sum_option,Fintype.sum_bool]
  cases b <;> simp [prior,pair,bin,reads] <;> ring

variable (hs : 0 < s) (ht : 0 < t) (he : 0 < ε) (le : ε ≤ 1/4) (a : 0 < α) (b : α ≤ 1)
include hs ht he le a b

theorem law_mem (d : Bool) : law s t ε α n r d ∈ stdSimplex ℝ (Reads n × Reads r) := by
  have m (i : Option Bool) := pair_mem
    (joint_mem (fun _ : Fin n => flag_mem (bin_nn hs ht he le false i)))
    (joint_mem (fun _ : Fin r => flag_mem (bin_nn hs ht he le d i)))
  have z := prior_mem a b
  refine ⟨fun x => sum_nonneg (s := univ) fun i _ => mul_nonneg (z.1 i) ((m i).1 x),?_⟩
  unfold law avg; rw [sum_comm]; simp only [← mul_sum,iid,(m _).2,mul_one,z.2]

theorem floor_mass (d : Bool) (x : Reads n × Reads r) :
    α*(reads t 0 n x.1 * reads t 0 r x.2) ≤ law s t ε α n r d x := by
  have z := prior_mem a b
  unfold law avg; rw [Fintype.sum_option]; exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (z.1 _) ((pair_mem (joint_mem (fun _ : Fin n => flag_mem (bin_nn hs ht he le false (some i))))
      (joint_mem (fun _ : Fin r => flag_mem (bin_nn hs ht he le d (some i))))).1 _))

def energy (s t ε : ℝ) (n : ℕ) :=
  ∑ x, (reads s (3*ε) n x - reads s (-(3*ε)) n x)^2 / reads t 0 n x

theorem contrast (b₀ : Bool) : 4*α * chi (law s t ε α n r (!b₀)) (law s t ε α n r b₀) ≤ energy s t ε n * energy s t ε r := by
  let d (n : ℕ) := fun x => reads s (3*ε) n x - reads s (-(3*ε)) n x
  let H (n : ℕ) := reads t 0 n
  change _ ≤ (∑ x, (d n x)^2 / H n x)*(∑ x, (d r x)^2 / H r x)
  rw [chi,mul_sum,sum_mul]; simp only [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hi : 0 < H n i := heavy_pos ht _
  have hj : 0 < H r j := heavy_pos ht _
  have lo := floor_mass hs ht he le a b b₀ (i,j)
  change α*(H n i*H r j) ≤ _ at lo
  have pos := lt_of_lt_of_le (by positivity : 0 < α*(H n i*H r j)) lo
  have eq : law s t ε α n r false (i,j) - law s t ε α n r true (i,j) = (1-α)/2 * (d n i*d r j) := by
    rw [law_eq,law_eq]; simp only [d,if_true,Bool.false_eq_true,if_false]; ring
  have sq : (law s t ε α n r (!b₀) (i,j) - law s t ε α n r b₀ (i,j))^2 = ((1-α)/2 * (d n i*d r j))^2 := by
    rw [← eq]; cases b₀ <;> simp only [Bool.not_false,Bool.not_true]; ring
  rw [sq,← mul_div_assoc,div_le_iff₀ pos]

  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
  have z : (1-α)^2 ≤ 1 := by nlinarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ d n i^2 * d r j^2 by positivity)]

end
end TransportGame.Pool.Odds
