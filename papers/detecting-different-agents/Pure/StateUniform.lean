import Pure.StateFilter

/-! Uniform small-scale limits. Histories may vary arbitrarily with the
perturbation parameter, including their lengths and interventions. -/
namespace Controlled.State
open Sharp Filter Topology Modes
noncomputable section

def prev (w : Word) := w.reverse.tail.reverse

def last (w : Word) : ℝ := (w.reverse.head?.map sign).getD 0

theorem last_abs (w : Word) : |last w| ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [last]
  | append_singleton w x _ => simp [last,sign]; split <;> norm_num

def back : ℕ → Word → ℝ
  | 0, _ => 0
  | 1, w => last w
  | k+2, w => back (k+1) (prev w)

theorem back_abs (k : ℕ) (w : Word) (h : 0 < k) (hw : k ≤ w.length) : |back k w| = 1 := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton w x _ =>
      cases k with
      | zero => simp [back,last,sign]; split <;> norm_num
      | succ k => simp only [back,prev,List.reverse_append,List.reverse_singleton,List.singleton_append,
          List.tail_cons,List.reverse_reverse]; apply ih _ (by omega); simp at hw; omega

namespace Modes.Run
variable {d : ℕ} {a : Modes d} {t : ℚ} (r : a.Run t)

def den (w) := 1/2 + last w * (t:ℝ) * (1+r.post (prev w) 0)

theorem den_pos (w) : 0 < r.den w := by
  induction w using List.reverseRecOn with
  | nil => norm_num [den,last]
  | append_singleton w x _ =>
    have h : 0 < r.prob w x := div_pos (r.pos _) (r.pos _)
    rw [r.chance] at h; simpa [den,last,prev] using h

theorem shift_post (w j) : r.den w * r.post w j =
    t/2 * r.post (prev w) (j+1) + last w * (t:ℝ)^2 * (1+r.post (prev w) 0) * a.lag (j+1) := by
  induction w using List.reverseRecOn with
  | nil => simp [prev,last,origin]
  | append_singleton w x _ =>
    have h := r.update w x j
    rw [r.chance] at h; simpa [den,last,prev] using h
end Modes.Run

variable {I : Type} {l : Filter I} {d e : ℕ} {a : Modes d} {b : Modes e} {t : I → ℚ}
  (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 0)) (r : ∀ i, a.Run (t i)) (s : ∀ i, b.Run (t i))

theorem vanish {f g : I → ℝ} (h : Tendsto f l (𝓝 0)) {C : ℝ} (hg : ∀ i, |g i| ≤ C) :
    Tendsto (fun i => f i * g i) l (𝓝 0) := by
  apply h.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := C)
  exact Eventually.of_forall fun i => by simpa using hg i

private theorem shrink {f : I → ℝ} (h : Tendsto f l (𝓝 0)) (w : I → Word) j :
    Tendsto (fun i => f i * (r i).post (w i) j) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun x => |a.col j x|)
  exact vanish h (C := C) fun i => (r i).bound _ _ fun x => hC ⟨x,rfl⟩

include ht

theorem fair (w : I → Word) (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    Tendsto (fun i => 1/2 + f i * (t i:ℝ) * (1+(r i).post (w i) 0)) l (𝓝 (1/2)) := by
  have u : Tendsto (fun i => f i * (t i:ℝ)) l (𝓝 0) := by simpa [mul_comm] using vanish ht hf
  have v := (u.add (shrink r u w 0)).const_add (1/2 : ℝ)
  simpa only [mul_add,mul_one,add_zero] using v

theorem den_limit (w : I → Word) : Tendsto (fun i => (r i).den (w i)) l (𝓝 (1/2)) :=
  fair ht r (prev ∘ w) (last ∘ w) (fun _ => last_abs _)

theorem small_post (w : I → Word) (j) : Tendsto (fun i => (r i).post (w i) j) l (𝓝 0) := by
  have v := (vanish ht (fun i => last_abs (w i))).mul ht
  simp only [zero_mul] at v
  have u := ((shrink r ht (prev ∘ w) (j+1)).div_const 2).add
    ((v.add (shrink r v (prev ∘ w) 0)).mul_const (a.lag (j+1) : ℝ))
  have f := u.div (den_limit ht r w) (by norm_num)
  simp only [zero_div,zero_add,zero_mul] at f
  refine f.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply,Function.comp_apply]
  rw [div_eq_iff (r i |>.den_pos _).ne',mul_comm ((r i).post _ _),(r i).shift_post]; ring

theorem base (w : I → Word) (j) : Tendsto (fun i => (r i).post (w i) j / t i) l (𝓝 0) := by
  have v := vanish ht (fun i => last_abs (w i))
  have u := ((small_post ht r (prev ∘ w) (j+1)).div_const 2).add
    ((v.add (shrink r v (prev ∘ w) 0)).mul_const (a.lag (j+1) : ℝ))
  have f := u.div (den_limit ht r w) (by norm_num)
  simp only [zero_div,zero_add,zero_mul] at f
  refine f.congr' (Eventually.of_forall fun i => ?_)
  have p : 0 < (t i:ℝ) := by exact_mod_cast (r i).ht
  simp only [Pi.div_apply,Function.comp_apply]
  rw [div_eq_div_iff (r i |>.den_pos _).ne' p.ne',mul_comm ((r i).post _ _),(r i).shift_post]; ring

#print axioms base
end
end Controlled.State
