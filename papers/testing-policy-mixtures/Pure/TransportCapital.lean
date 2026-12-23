import Pure.TransportFreshStep
import Pure.TransportTelescopeTail
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical Compensated
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] {M H : ℕ} {x x' : Full D M H} {fb fb' : ℕ → D}
variable (ref : D → Word (M*H+1)) (y : D → ℝ) (t : ℝ)

theorem capital_nn (h : Clock.History G D) : 0 ≤ capital ref y t fb x h := by
  unfold capital; dsimp only; split <;> positivity

theorem advance (h : Clock.History G D) (o : Option (G × D)) :
    capital ref y t fb x (o::h) ≤ capital ref y t fb x h *
      factor ref y t fb x h (removals x (H-h.length)) (o.isSome,fb h.length) := by
  by_cases hc : admissible x ∧ cleanPath x (o::h)
  · have ha := hc.1
    obtain ⟨hh,ho⟩ := hc.2
    have eq := clean_jump ref fb ha h o ho
    simp only [Compensated.jump] at eq
    simp only [capital,if_pos hc,if_pos (And.intro ha hh),factor,← exp_add,total]
    apply le_of_eq; congr 1
    unfold pathDrift pathBudget
    rw [← eq]; ring
  · have v : capital ref y t fb x (o::h) = 0 := by simp [capital,hc]
    rw [v]; exact mul_nonneg (capital_nn ref y t h) (exp_pos _).le
#print axioms advance

theorem factor_eq (h : Clock.History G D) (a : past (H-h.length) x x') :
    factor ref y t fb x h = factor ref y t fb' x' h := by
  have s := a.stock (k:=H-h.length) le_rfl
  have v : values (aux ref fb x) h = values (aux ref fb' x') h := by
    funext i; simp only [values,aux,s]
  have p : plus (aux ref fb x) h = plus (aux ref fb' x') h := by
    funext i; unfold plus; rw [v]; rfl
  have m : minus (aux ref fb x) h = minus (aux ref fb' x') h := by
    funext i; unfold minus; rw [v]; rfl
  funext u i; simp only [factor,pathDrift,pathBudget,m,p,mass,s]

theorem fresh_advance (h : Clock.History G D) (hj : h.length < H) (o : Option (G × D)) (d : D) :
    capital ref y t (Function.update fb h.length d) x (o::h) ≤ capital ref y t fb x h *
      factor ref y t fb x h (removals x (H-h.length)) (o.isSome,d) := by
  have c : capital ref y t (Function.update fb h.length d) x h = capital ref y t fb x h :=
    capital_eq ref y t (r:=0) (fun _ _ _ => rfl) h (by omega) (fun j e => Function.update_of_ne e.ne _ _)
  have f := factor_eq ref y t (fb:=Function.update fb h.length d) (fb':=fb) (x:=x) (x':=x) h (fun _ _ _ => rfl)
  simpa only [c,f,Function.update_self] using advance ref y t (fb:=Function.update fb h.length d) (x:=x) h o
#print axioms fresh_advance

variable [Fintype G] [Nonempty G] (P : G → D → ℝ) (η γ : ℝ)

theorem contraction (hm : 1 ≤ (M:ℝ)) (hy : y ∈ stdSimplex ℝ D)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (ht : |t| ≤ 1) (h : Clock.History G D) (hj : h.length < H) :
    avg (joint (markedLaw M H y)) (fun x => reach (weight M P (learn η γ (aux ref fb x))) h *
      avg y (fun d => Clock.step M P (learn η γ (aux ref fb x)) h
        (fun o => capital ref y t (Function.update fb h.length d) x (o::h)))) ≤
    avg (joint (markedLaw M H y)) (fun x => reach (weight M P (learn η γ (aux ref fb x))) h * capital ref y t fb x h) := by
  let p (x : Full D M H) : Clock.History G D → G → ℝ := learn η γ (aux ref fb x)
  have hp (x k) : p x k ∈ stdSimplex ℝ G := (learn_mem ..).1
  let R (x) := reach (weight M P (p x)) h
  have hr (x) : 0 ≤ R x := reach_nonneg (weight_nonneg (hp x) hP hm) h
  let B (x) := R x * capital ref y t fb x h
  let F (x) (u : Address D M H → Bool) := B x * avg (pair (bit (1/(M:ℝ))) y) (factor ref y t fb x h u)
  refine le_trans ?_ (contract (Nat.sub_pos_of_lt hj) (Nat.sub_le _ _) hm hy F B ?_ ?_)
  · apply avg_le (joint_mem (marked_mem hm (by omega) hy)); intro x
    unfold F B; rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (hr x)
    rw [← pair_step (hp x) hP M h y (factor ref y t fb x h _), ← avg_scale]
    apply avg_le hy; intro d
    change Clock.step M P (p x) h _ ≤ _
    rw [step_weight (hp x) hP, step_weight (hp x) hP, mul_sum]
    apply sum_le_sum; intro o _; rw [mul_left_comm (capital ref y t fb x h)]
    exact mul_le_mul_of_nonneg_left (fresh_advance ref y t h hj o d) (weight_nonneg (hp x) hP hm h o)
  · intro x z a
    have l : H-h.length+h.length ≤ H := by omega
    unfold F B R p
    rw [reach_eq ref P η γ (fb:=fb) (fb':=fb) a h l, capital_eq ref y t (fb':=fb) a h l (fun _ _ => rfl),factor_eq ref y t (fb:=fb) (fb':=fb) h a]
  · intro x; unfold F; rw [avg_scale]
    by_cases ok : admissible x
    · apply mul_le_of_le_one_right (mul_nonneg (hr x) (capital_nn ref y t h))
      have v := factor_mgf ref y t P η γ (fb:=fb) ok hm hy hP ht h hj
      have e (u) := pair_step (hp x) hP M h y (factor ref y t fb x h u)
      unfold p at e; simp_rw [e] at v; exact v
    · simp [B,capital,ok]
#print axioms contraction

theorem exchange {A B : Type} [Fintype A] [Fintype B] (w : A → ℝ) (v : B → ℝ) (f : A → B → ℝ) :
    avg w (fun a => avg v (fun b => f a b)) = avg v (fun b => avg w (fun a => f a b)) := by
  simp only [avg,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro b _; apply sum_congr rfl; intros; ring


theorem telescope (ref : D → Word (M*H+1)) {P : G → D → ℝ} {y : D → ℝ} (hm : 1 ≤ (M:ℝ)) (hH : 0 < H)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (feed : (Fin H → D) → ℕ → D) (hfeed : ∀ u (i : Fin H), feed u i.val = u i) (η γ t z : ℝ) (ht : |t| ≤ 1) :
    avg (joint (markedLaw M H y)) (fun x => avg (iid y H) (fun u =>
      let e := aux ref (feed u) x
      Clock.physical M P (learn η γ e) (fun h => if admissible x ∧ cleanPath x h ∧
        z + t^2 * total (pathBudget x) h ≤ t * (potential e h - potential (G:=G) e [] - total (gain e) h -
          total (pathDrift ref (feed u) y x) h) then 1 else 0) H [])) ≤ exp (-z) := by
  refine telescope_of_step ref hm hH hP hy feed η γ t z ?_
  intro h hj
  rw [pair_avg,pair_avg]
  dsimp only
  have e (x) := fresh_step ref y t P η γ hy hP feed hfeed x h hj
  simp only [e]
  rw [exchange (joint (markedLaw M H y)) (iid y H), exchange (joint (markedLaw M H y)) (iid y H)]
  exact avg_le (show iid y H ∈ stdSimplex ℝ _ from joint_mem fun _ => hy) fun u =>
    contraction (fb:=feed u) ref y t P η γ hm hy hP ht h hj
#print axioms telescope
