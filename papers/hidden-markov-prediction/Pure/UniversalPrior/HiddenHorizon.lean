import Pure.UniversalPrior.HiddenHitting

/-! A splitting terminal class cannot be left. Thus first entrance through
time n equals occupancy at n, which can be read off from one layer. -/
namespace UniversalPrior.Hidden
open Weak Finset Filter
open scoped Classical Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)
noncomputable section

def reached (n : ℕ) (s : S) := ∑ j ∈ range (n+1), firstAt c j s

theorem reached_one {s : S} (h : Closed c s ∧ Split c s) (n : ℕ) : reached c n s = 1 := by
  rw [reached,sum_range_succ']; simp [firstAt,h]

theorem reached_step (n : ℕ) (s : S) :
    reached c (n+1) s = ∑ b, ∑ t, c.step s b t * reached c n t := by
  by_cases h : Closed c s ∧ Split c s
  · rw [reached_one c h,← c.sum s]
    refine sum_congr rfl fun b _ => sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < c.step s b t
    · have r : Reach c s t := ⟨[b],by simpa using ht⟩
      have g : Closed c t ∧ Split c t := ⟨fun u hu => onward c (h.1 _ (onward c r hu)) r,
        split_pull c (h.1 _ r) h.2⟩
      rw [reached_one c g,mul_one]
    rw [le_antisymm (le_of_not_gt ht) (step_nonneg _ _ _ _),zero_mul]
  rw [reached,sum_range_succ']
  simp only [firstAt,h,if_false,add_zero]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; simp only [reached,mul_sum]

theorem hitBefore_initial (n : ℕ) : hitBefore c (n+1) = ∑ s, c.initial s * reached c n s := by
  simp only [hitBefore,firstEntry,reached,mul_sum]; rw [sum_comm]

theorem layer_next (n : ℕ) (f : Word → ℝ) :
    ∑ x ∈ (layerWords (n+1)).toFinset, f x = ∑ b, ∑ x ∈ (layerWords n).toFinset, f (b::x) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => p.1::p.2)
  · intro p hp; simpa [in_layerWords] using (mem_product.mp hp).2
  · intro a _ b _ h; exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  · intro x hx
    cases x with
    | nil => simp [in_layerWords] at hx
    | cons b x => exact ⟨(b,x),by simpa [in_layerWords] using hx,rfl⟩
  · intros; rfl

private theorem reached_layer (n : ℕ) (s : S) : reached c n s =
    ∑ x ∈ (layerWords n).toFinset, ∑ t ∈ univ.filter (fun t => Closed c t ∧ Split c t), kernel c s x t := by
  induction n generalizing s with
  | zero =>
    have e : (layerWords 0).toFinset = {[]} := by ext; simp [in_layerWords]
    rw [e,sum_singleton]; simp [reached,firstAt,kernel]
  | succ n ih =>
    rw [reached_step,layer_next]
    refine sum_congr rfl fun b _ => ?_
    simp only [ih,kernel,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm

theorem hitBefore_layer (n : ℕ) : hitBefore c (n+1) =
    ∑ x ∈ (layerWords n).toFinset, ∑ t ∈ univ.filter (fun t => Closed c t ∧ Split c t), flow c x t := by
  rw [hitBefore_initial]
  simp only [flow,reached_layer,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem diffuse_gt_iff (q : ℝ) : q < diffuse c ↔
    ∃ n, q < ∑ x ∈ (layerWords n).toFinset, ∑ t ∈ univ.filter (fun t => Closed c t ∧ Split c t), flow c x t := by
  simp_rw [← hitBefore_layer]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := ((hitBefore_tendsto c).eventually_const_lt h).exists
    exact ⟨n,hn.trans_le (hitBefore_mono c (Nat.le_succ _))⟩
  · rintro ⟨n,hn⟩
    exact hn.trans_le (ge_of_tendsto (hitBefore_tendsto c) ((eventually_ge_atTop (n+1)).mono fun _ h => hitBefore_mono c h))

#print axioms diffuse_gt_iff
end
end UniversalPrior.Hidden
