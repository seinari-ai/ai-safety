import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square-root mirror step. Solve the normalizing scalar on an explicit
compact interval. The stability cost is local, with no minimum-probability
cutoff. -/
namespace TransportGame.Mirror
open Real Finset
noncomputable section
variable {A : Type} [Fintype A]

def interior (p : A → ℝ) : Prop := p ∈ stdSimplex ℝ A ∧ ∀ i, 0 < p i

def potential (u p : A → ℝ) := ∑ i, (u i / √(p i) + √(p i) - 2 * √(u i))

def uniform : A → ℝ := fun _ => (Fintype.card A : ℝ)⁻¹

variable {u p l : A → ℝ} {η : ℝ}

theorem potential_nonneg (hu : u ∈ stdSimplex ℝ A) (hp : interior p) :
    0 ≤ potential u p := by
  refine sum_nonneg fun i _ => ?_
  have pos := sqrt_pos_of_pos (hp.2 i)
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [zero_mul,sub_mul,add_mul,div_mul_cancel₀ _ pos.ne']
  nlinarith [sq_sqrt (hu.1 i),sq_nonneg (√(p i) - √(u i))]

variable [Nonempty A]

theorem uniform_mem : interior (uniform : A → ℝ) := by
  have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨⟨fun _ => (inv_pos.mpr pos).le,by simp [uniform,pos.ne']⟩,fun _ => inv_pos.mpr pos⟩

theorem initial (hu : u ∈ stdSimplex ℝ A) : potential u uniform ≤ 2 * √(Fintype.card A : ℝ) := by
  have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have eq : (Fintype.card A : ℝ) * (√(Fintype.card A : ℝ))⁻¹ = √(Fintype.card A : ℝ) := by
    rw [← div_eq_mul_inv,div_eq_iff (sqrt_pos_of_pos pos).ne',← sq,sq_sqrt pos.le]
  unfold potential
  simp only [uniform,sqrt_inv,div_eq_mul_inv,inv_inv,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,hu.2,one_mul,sum_const,card_univ,nsmul_eq_mul,eq]
  linarith [sum_nonneg (s := univ) (f := fun i => 2 * √(u i)) (fun i _ => by positivity)]

private theorem normalize (v : A → ℝ) :
    ∃ q, interior q ∧ ∃ c : ℝ, ∀ i, 1 / √(q i) = v i + c := by
  obtain ⟨a,_,lo⟩ := exists_min_image univ v univ_nonempty
  let k : ℝ := Fintype.card A
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  let F (t : ℝ) (i : A) := (1 / (v i + t))^2
  let J := Set.Icc (1-v a) (k-v a)
  have pos (t : ℝ) (ht : t ∈ J) (i : A) : 0 < v i + t := by linarith [lo i (mem_univ _),ht.1]
  have cont : ContinuousOn (fun t => ∑ i, F t i) J := by
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (pos t ht i).ne')).pow 2
  have lower : 1 ≤ ∑ i, F (1-v a) i := by
    have he : F (1-v a) a = 1 := by simp [F,show v a + (1-v a) = 1 by ring]
    exact he.ge.trans (single_le_sum (f := F (1-v a)) (fun i _ => sq_nonneg _) (mem_univ a))
  have upper : ∑ i, F (k-v a) i ≤ 1 := by
    have pk : 0 < k := by linarith
    calc
      _ ≤ ∑ _i : A, 1/k := by
        refine sum_le_sum fun i _ => ?_
        have b := one_div_le_one_div_of_le pk (show k ≤ v i + (k-v a) by linarith [lo i (mem_univ _)])
        have c : 1/k ≤ 1 := (div_le_iff₀ pk).mpr (by linarith)
        have d : 0 ≤ 1/(v i + (k-v a)) := by apply div_nonneg zero_le_one; linarith [lo i (mem_univ _)]
        unfold F; nlinarith
      _ = 1 := by rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_one_div_cancel pk.ne'
  obtain ⟨t,ht,s⟩ := intermediate_value_Icc' (show 1-v a ≤ k-v a by linarith) cont
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨upper,lower⟩)
  refine ⟨F t,⟨⟨fun i => sq_nonneg _,s⟩,fun i => pow_pos (one_div_pos.mpr (pos t ht i)) 2⟩,t,fun i => ?_⟩
  dsimp [F]; rw [sqrt_sq (one_div_pos.mpr (pos t ht i)).le,one_div_one_div]

def step (η : ℝ) (p l : A → ℝ) : A → ℝ :=
  (normalize (fun i => 1 / √(p i) + η * l i)).choose

theorem step_mem (η : ℝ) (p l : A → ℝ) : interior (step η p l) :=
  (normalize (fun i => 1 / √(p i) + η * l i)).choose_spec.1

theorem scalar {a b u x c : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (e : 1/b = 1/a+x+c) :
    x * (a^2-u) ≤ (u/a+a-2*√u) - (u/b+b-2*√u) + x^2*a^3 + c*(u-b^2) := by
  have eq : (u/a+a-2*√u) - (u/b+b-2*√u) + c*(u-b^2) =
      (a-b)^2/a + x*(b^2-u) := by
    rw [show c = 1/b-1/a-x by linarith]
    field_simp; ring
  have cost : x*(a^2-b^2) ≤ (a-b)^2/a + x^2*a^3 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add,mul_div_cancel₀ _ ha.ne']
    nlinarith [sq_nonneg (a-b-x*a^2),mul_nonneg (mul_nonneg hx ha.le) (sq_nonneg (a-b))]
  linarith

theorem step_bound (hp : interior p) (hu : u ∈ stdSimplex ℝ A) (he : 0 < η)
    (hl : ∀ i, 0 ≤ l i) :
    η * (∑ i, (p i-u i)*l i) ≤ potential u p - potential u (step η p l) +
      η^2 * ∑ i, p i * √(p i) * (l i)^2 := by
  let q := step η p l
  have hq : interior q := step_mem _ _ _
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ i, 1 / √(q i) = 1 / √(p i) + η * l i + c :=
    (normalize (fun i => 1 / √(p i) + η * l i)).choose_spec.2
  have b (i : A) : η*((p i-u i)*l i) ≤
      (u i / √(p i) + √(p i) - 2 * √(u i)) - (u i / √(q i) + √(q i) - 2 * √(u i)) +
      η^2 * (p i * √(p i) * (l i)^2) + c*(u i-q i) := by
    have h := scalar (u := u i) (sqrt_pos_of_pos (hp.2 i)) (sqrt_pos_of_pos (hq.2 i))
      (mul_nonneg he.le (hl i)) (hc i)
    rw [pow_succ (√(p i)) 2,sq_sqrt (hp.1.1 i),sq_sqrt (hq.1.1 i)] at h
    linarith
  have s := sum_le_sum (s := univ) fun i _ => b i
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hu.2,hq.1.2,sub_self,mul_zero,add_zero] at s
  simpa only [potential,sum_add_distrib,sum_sub_distrib,← mul_sum] using s

#print axioms step_bound
end
end TransportGame.Mirror
