import Goodhart.Comparison

/-! A strict adaptivity premium over the best randomized, precommitted, fully covered
comparison schedule. Two prompts, four paid queries, noise 1/4, correct reward 1, error −2.
Natural-number recursions below are proved equivalent to the real game before evaluation. -/

noncomputable section
namespace Goodhart.ExampleAdaptive
open Finset Cube

def R : Stakes := ⟨1,2,by norm_num,by norm_num⟩
def noise : Rate := ⟨1/4, by norm_num⟩
def F := R.payoff allPolicies
def M := Survey.tasks half (fun _ => F)
def Q := ask (fun _ : Bool => noise)

def win (a b : ℕ) := max (a-2*b) (b-2*a)

lemma natural_sub (a b : ℕ) : ((a-b : ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

lemma win_spec (a b : ℕ) : F.value (vec a b) = win a b := by
  rw [F, R.reject_value,win, Nat.cast_max, natural_sub,natural_sub]
  simp [R,max_left_comm, max_comm]

def states (a b c d : ℕ) : Weights Bool := fun t => if t then vec a b else vec c d

def game (n a b c d : ℕ) := bellman Q M n (joint (states a b c d))

def solve : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c,d => (c+d)*win a b + (a+b)*win c d
  | n+1,a,b,c,d => max (solve n (3*a) b c d + solve n a (3*b) c d)
                         (solve n a b (3*c) d + solve n a b c (3*d))

lemma base (a b c d : ℕ) : game 0 a b c d = (solve 0 a b c d : ℝ) / 2 := by
  have hv : valid (states a b c d) := by
    intro i j; cases i <;> cases j <;> simp [states]
  have e : (univ : Finset Bool) = {true,false} := by decide
  have h₁ : others (states a b c d) true = (c:ℝ)+d := by simp [others,e,states]
  have h₂ : others (states a b c d) false = (a:ℝ)+b := by simp [others,show (univ : Finset Bool) = {false,true} by decide,states]
  change (Survey.tasks half (fun _ => F)).value _ = _
  rw [terminal _ _ (fun _ => noise) half_prob hv, cost, Fintype.sum_bool, h₁,h₂,V_zero,V_zero]
  simp only [states,half,if_true,Bool.false_eq_true,if_false,vec_true,vec_false, win_spec, solve,
    Nat.cast_add,Nat.cast_mul]
  ring

lemma bool_max (f : Bool → ℝ) : univ.sup' univ_nonempty f = max (f true) (f false) := by
  apply le_antisymm
  · apply sup'_le; intro i _; cases i <;> simp
  · exact max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _))

lemma branch (n a b c d : ℕ) (i y : Bool) :
    bellman Q M n ((Q i).update (joint (states a b c d)) y) = 1/4 *
      game n (if i && y then 3*a else a) (if i && !y then 3*b else b)
        (if !i && y then 3*c else c) (if !i && !y then 3*d else d) := by
  unfold game
  rw [← active_value, ← active_value, ← Menu.value_scale _ _ (by norm_num : (0:ℝ) ≤ 1/4)]
  congr 1
  funext θ
  simp only [Q,ask,Channel.update,joint,Fintype.prod_bool,states, noise]
  cases i <;> cases y <;> cases θ true <;> cases θ false <;> simp <;> ring

lemma solve_spec (n a b c d : ℕ) : game n a b c d = (solve n a b c d : ℝ) / (2*4^n) := by
  induction n generalizing a b c d with
  | zero => simpa using base a b c d
  | succ n ih =>
    rw [game,bellman,bool_max]
    simp only [Fintype.sum_bool, branch, Bool.true_and,Bool.false_and,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false, if_true,ih,solve,Nat.cast_max,Nat.cast_add]
    rw [← max_div_div_right (by positivity : (0:ℝ) ≤ 2*4^(n+1))]
    congr 1 <;> rw [pow_succ] <;> ring

theorem interactive_exact : (active Q M 4).Exact (115/256) := by
  have h : (active Q M 4).Exact (bellman Q M 4 (uniform (Bool → Bool))) :=
    adaptive half (fun _ => F) (fun _ => R.fair_all) _ _
  have e : uniform (Bool → Bool) = fun θ => (1:ℝ)/4 * joint (states 1 1 1 1) θ := by
    funext θ; simp [uniform, joint, states, vec]
  have he : bellman Q M 4 (uniform (Bool → Bool)) = 115/256 := by
    rw [e,← active_value, Menu.value_scale _ _ (by norm_num : (0:ℝ) ≤ 1/4), active_value]
    change (1:ℝ)/4 * game 4 1 1 1 1 = _
    rw [solve_spec, show solve 4 1 1 1 1 = 920 by decide]; norm_num
  rwa [he] at h

def single : ℕ → ℕ → ℕ → ℕ
  | 0,a,b => win a b
  | n+1,a,b => single n (3*a) b + single n a (3*b)

lemma single_spec (n a b : ℕ) : V F certain noise n a b = (single n a b : ℝ) / 4^n := by
  induction n generalizing a b with
  | zero => simpa [single,V_zero] using win_spec a b
  | succ n ih =>
    have e (x : ℕ) : (1-noise.val) * x = (1:ℝ)/4 * (↑(3*x:ℕ) : ℝ) := by simp [noise]; ring
    rw [V_certain,revealed, e,e]
    change V F certain noise n (1/4 * _) (1/4*b) + V F certain noise n (1/4*a) (1/4*_) = _
    rw [V_scale _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 1/4),V_scale _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 1/4),
      ih,ih,single,Nat.cast_add,pow_succ]; ring

lemma one_prompt (n : ℕ) : optimum F certain noise n = (single n 1 1 : ℝ) / (2*4^n) := by
  have h := V_scale F certain noise n 1 1 (by norm_num : (0:ℝ) ≤ 1/2)
  have e := single_spec n 1 1
  rw [Nat.cast_one] at e
  rw [mul_one,e] at h
  rw [optimum,h];ring

lemma count_total {n : ℕ} (s : Fin n → Bool) : counts s true + counts s false = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (Fin.tail s)
    rw [counts,bump]; cases s 0 <;> simp <;> omega

theorem committed_exact : (designs (fun _ => noise) M 4).Exact (7/16) := by
  let score := fun s : Fin 4 → Bool => ∑ i, half i * optimum F certain noise (counts s i)
  have h : (designs (fun _ => noise) M 4).Exact (univ.sup' univ_nonempty score) :=
    committed half (fun _ => F) _ half_prob (fun _ => R.fair_all) 4
  have eval (s : Fin 4 → Bool) (i j : ℕ) (hi : counts s true = i) (hj : counts s false = j) :
      score s = (1:ℝ)/2 * ((single i 1 1 : ℝ)/(2*4^i)) + 1/2 * ((single j 1 1 : ℝ)/(2*4^j)) := by
    simp only [score,Fintype.sum_bool,hi,hj,one_prompt,half,vec_true,vec_false]
  have hx : univ.sup' univ_nonempty score = 7/16 := by
    apply le_antisymm
    · apply sup'_le
      intro s _
      have ht := count_total s
      have hh : counts s true = 0 ∨ counts s true = 1 ∨ counts s true = 2 ∨ counts s true = 3 ∨ counts s true = 4 := by omega
      rcases hh with e|e|e|e|e
      · rw [eval s 0 4 e (by omega)]; norm_num [single,win]
      · rw [eval s 1 3 e (by omega)]; norm_num [single,win]
      · rw [eval s 2 2 e (by omega)]; norm_num [single,win]
      · rw [eval s 3 1 e (by omega)]; norm_num [single,win]
      · rw [eval s 4 0 e (by omega)]; norm_num [single,win]
    · let s : Fin 4 → Bool := fun i => decide (i.val < 2)
      apply le_trans _ (le_sup' score (mem_univ s))
      rw [eval s 2 2 (by decide +revert) (by decide +revert)]; norm_num [single,win]
  rwa [hx] at h

theorem premium : ∃ x ∈ (active Q M 4).carrier, ∀ y ∈ (designs (fun _ => noise) M 4).carrier,
    ∃ θ, y θ + 3/256 ≤ x θ := by
  obtain ⟨x,hx,h⟩ := interactive_exact.1
  refine ⟨x,hx, fun y hy => ?_⟩
  obtain ⟨θ,hθ⟩ := committed_exact.2 y hy
  exact ⟨θ,by linarith [h θ]⟩

end Goodhart.ExampleAdaptive
