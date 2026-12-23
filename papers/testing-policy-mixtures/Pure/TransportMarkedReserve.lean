import Pure.TransportHazard

/-! Disintegrate the independent marked tapes. The occupied address gets
its own removal time. The label-blind history is a function of that time
table and OR, even if removal times are disclosed in advance. -/
namespace TransportGame.Pool.Reserve
open Finset Crossing
open scoped Classical
noncomputable section
variable {D : Type} {M H n : ℕ}

abbrev Schedule (D : Type) (n H : ℕ) := D → Fin n → Fin H
abbrev MarkedGrid (D : Type) (n H : ℕ) := Bool × D × Fin n → Bool × Fin H

def bits (u : MarkedGrid D n H) (b : Bool) : Grid D n := fun a i => (u (b,a,i)).1

def shown (u : MarkedGrid D n H) : Schedule D n H := fun a i => (u (bits u true a i,a,i)).2

def hidden (u : MarkedGrid D n H) : Schedule D n H := fun a i => (u (!(bits u true a i),a,i)).2

private def unpack : MarkedGrid D n H ≃
    Schedule D n H × Grid D n × Grid D n × Schedule D n H where
  toFun u := (shown u,bits u true,bits u false,hidden u)
  invFun z := fun ⟨b,a,i⟩ => (if b then z.2.1 a i else z.2.2.1 a i,
    if b = z.2.1 a i then z.1 a i else z.2.2.2 a i)
  left_inv u := by
    funext ⟨b,a,i⟩; apply Prod.ext
    · cases b <;> rfl
    · by_cases h : (u (true,a,i)).1 = true <;> cases b <;> simp [shown,hidden,bits,h]
  right_inv z := by
    rcases z with ⟨s,w,h,t⟩; simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_,?_⟩ <;> funext a i <;> simp [shown,bits,hidden]

variable [Fintype D] [DecidableEq D]

def schedules (D : Type) [Fintype D] (n H : ℕ) := joint (fun _ : D => joint (fun _ : Fin n => uniform H))

theorem split_marks (hh : 0 < H) (p : D → Fin n → ℝ)
    (f : Schedule D n H → Grid D n → Grid D n → ℝ) :
    avg (joint (fun i : Bool × D × Fin n => marked H (p i.2.1 i.2.2)))
      (fun u => f (shown u) (bits u true) (bits u false)) =
    avg (schedules D n H) (fun s => avg (law p) (fun w => avg (law p) (f s w))) := by
  let q := schedules D n H
  let L := pair q (pair (law p) (pair (law p) q))
  have v : q ∈ stdSimplex ℝ _ := joint_mem fun _ => joint_mem fun _ => uniform_mem hh
  calc
    _ = avg L (fun z => f z.1 z.2.1 z.2.2.1) := by
      refine Fintype.sum_equiv unpack _ _ fun u => ?_
      change _ = L (shown u,bits u true,bits u false,hidden u) * f (shown u) (bits u true) (bits u false)
      congr 1
      simp only [L,q,pair,law,schedules,joint,Slots.mass,marked,Fintype.prod_prod_type,
        Fintype.prod_bool,← prod_mul_distrib,bits,uniform]
      refine prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => ?_; ring
    _ = _ := by simp only [L,pair_avg,avg_const v]; rfl

theorem marked_recolor (hh : 0 < H) (p : D → Fin n → ℝ)
    (f : Schedule D n H → Grid D n → Grid D n → Grid D n → ℝ) :
    avg (joint (fun i : Bool × D × Fin n => marked H (p i.2.1 i.2.2)))
      (fun u => if clean (bits u true) (bits u false) then
        f (shown u) (join (bits u true) (bits u false)) (bits u true) (bits u false) else 0) =
    avg (schedules D n H) (fun s => avg (law p) (fun w => avg (law p) (fun h => if clean w h then
      avg (joint (fun _ : D => fair n)) (fun c => f s (join w h)
        (fun a => mask (join w h a) (fun i => !(c a i))) (fun a => mask (join w h a) (c a))) else 0))) := by
  rw [split_marks hh p (fun s w h => if clean w h then f s (join w h) w h else 0)]
  exact sum_congr rfl fun s _ => congrArg (_ * ·) (recolor p (f s))

theorem marked_doubles (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D) :
    avg (joint (markedLaw M H y)) (fun u => if clean (bits u true) (bits u false) then 0 else 1) ≤
      (H:ℝ)/(4*(M:ℝ)^3) := by
  unfold markedLaw
  rw [split_marks hh (rates M H y) (fun _ w h => if clean w h then 0 else 1),
    avg_const (show schedules D (M*H) H ∈ stdSimplex ℝ _ from joint_mem fun _ => joint_mem fun _ => uniform_mem hh)]
  exact double_budget hm hy H

def retain (s : Schedule D n H) (x : Grid D n) (r : ℕ) : Grid D n :=
  fun a i => x a i && decide ((s a i).val < r)

omit [Fintype D] [DecidableEq D] in
theorem retain_bits (u : MarkedGrid D n H) (ok : clean (bits u true) (bits u false)) (r : ℕ) (b : Bool) :
    retain (shown u) (bits u b) r = fun a i => alive (u (b,a,i)) r := by
  funext a i
  have e := ok a i; unfold bits at e
  cases b <;> by_cases h : (u (true,a,i)).1 = true <;> simp_all [retain,shown,bits,alive]

/-- Conditional drift at any tick, with a test function of the whole
uncolored arrival/removal history (and an arbitrary externally fixed seed). -/
theorem marked_drift (hh : 0 < H) (p : D → Fin n → ℝ) (r : ℕ)
    (B : Schedule D n H → Grid D n → ℝ) (t : D → ℝ) (g : D → ℝ → ℝ) :
    avg (joint (fun i : Bool × D × Fin n => marked H (p i.2.1 i.2.2)))
      (fun u => if clean (bits u true) (bits u false) then
        B (shown u) (join (bits u true) (bits u false)) * ∑ a,
          (t a - 2*Slots.count (retain (shown u) (bits u true) r a)) *
            g a (Slots.count (retain (shown u) (bits u false) r a)) else 0) =
    avg (schedules D n H) (fun s => avg (law p) (fun w => avg (law p) (fun h => if clean w h then
      B s (join w h) * ∑ a, (t a * thin (retain s (join w h) r a) (g a) -
        deletion (retain s (join w h) r a) (g a)) else 0))) := by
  rw [marked_recolor hh p (fun s x w h => B s x * ∑ a,
    (t a - 2*Slots.count (retain s w r a)) * g a (Slots.count (retain s h r a)))]
  refine sum_congr rfl fun s _ => congrArg (_ * ·) (sum_congr rfl fun w _ => congrArg (_ * ·)
    (sum_congr rfl fun h _ => congrArg (_ * ·) ?_))
  dsimp only; split
  · have eq (x c : Grid D n) : retain s (fun a => mask (x a) (c a)) r =
        fun a => mask (retain s x r a) (c a) := by funext a i; simp [retain,mask,Bool.and_right_comm]
    simp only [eq,avg_scale,avg_sum]; congr 1; refine sum_congr rfl fun a _ => ?_
    rw [marginal (fun _ : D => fair_mem (n:=n)) a (fun c => (t a - 2*Slots.count (mask (retain s (join w h) r a) (fun j => !(c j)))) * g a (Slots.count (mask (retain s (join w h) r a) c)))]
    exact thin_score ..
  · rfl

private theorem atom {I : Type} [Fintype I] [DecidableEq I] (x : I → Bool) (f : (I → Bool) → ℝ) :
    f x = ∑ v, f v * ∏ i, hit (v i) (x i) := by
  rw [sum_eq_single x]
  · simp [hit]
  · intro v _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (show hit (v i) (x i) = 0 by simp [hit,Ne.symm hi]),mul_zero]
  · simp

private theorem marked_hit (hh : 0 < H) (q : ℝ) (r : ℕ) (b : Bool) :
    avg (marked H q) (fun x => hit b (alive x r)) = bit (q * (min H r:ℕ) / (H:ℝ)) b := by
  cases b
  · have eq (c : Bool) : hit false c = 1 - hit true c := by cases c <;> norm_num [hit]
    simp_rw [eq]
    have total : ∑ x, marked H q x = 1 := by
      simp only [marked,pair,Fintype.sum_prod_type,← mul_sum,(uniform_mem hh).2,mul_one]; simp [bit]
    have a := alive_mean q H r
    simp only [avg,mul_sub,mul_one,sum_sub_distrib,total] at a ⊢
    rw [a]; rfl
  · exact alive_mean q H r

/-- Unrestricted surviving tapes have independent entries of the thinned
rate. This identity is used *after* majorizing the nonnegative clean term. -/
theorem survivors (hh : 0 < H) (p : D → Fin n → ℝ) (r : ℕ) (f : Grid D n → Grid D n → ℝ) :
    avg (joint (fun i : Bool × D × Fin n => marked H (p i.2.1 i.2.2)))
      (fun u => f (fun a i => alive (u (true,a,i)) r) (fun a i => alive (u (false,a,i)) r)) =
    let μ := law (fun a i => p a i * (min H r:ℕ) / (H:ℝ))
    avg μ (fun w => avg μ (f w)) := by
  let I := Bool × D × Fin n
  let F := fun x : I → Bool => f (fun a i => x (true,a,i)) (fun a i => x (false,a,i))
  let P := fun i : I => marked H (p i.2.1 i.2.2)
  let μ := law (fun a i => p a i * (min H r:ℕ) / (H:ℝ))
  let e : (I → Bool) ≃ Grid D n × Grid D n :=
    ⟨fun x => (fun a i => x (true,a,i),fun a i => x (false,a,i)),
      fun z i => if i.1 then z.1 i.2.1 i.2.2 else z.2 i.2.1 i.2.2,
      by intro x; funext ⟨b,a,i⟩; cases b <;> rfl, by intro z; rfl⟩
  change avg (joint P) (fun u => F (fun i => alive (u i) r)) = avg μ (fun w => avg μ (f w))
  simp_rw [fun u : I → Bool × Fin H => atom (fun i => alive (u i) r) F]
  rw [avg_sum,← pair_avg μ μ (fun z => f z.1 z.2)]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  dsimp only
  rw [avg_scale, independent P (fun i a => hit (x i) (alive a r))]
  change F x * _ = _ * F x
  rw [mul_comm]; congr 1
  simp only [I,P,marked_hit hh,Fintype.prod_prod_type,Fintype.prod_bool,μ,pair,law,Slots.mass,joint,e,Equiv.coe_fn_mk]

#print axioms marked_recolor
#print axioms marked_doubles
#print axioms marked_drift
#print axioms survivors
end
end TransportGame.Pool.Reserve
