import Pure.TransportCategoricalAudit
import Pure.TransportRealize

/-! Draw one arm, one row and a private channel-selection bit. A single
reset returns the symbol, with which both game policies can update. -/
namespace TransportGame.Categorical
open Controlled Controlled.Experiment Finset
open scoped Classical
noncomputable section
variable {A X G D : Type} [Fintype D] {k : ℕ}

/-- Sample the random continuation at every possible answer on the private
tape. Only the selected continuation is actually run. -/
private theorem product (a : A) (f : D → Experiment A D k) (s : Finset D) (g : D → Test A D k) :
    ∃ e : Experiment A D (k+1), ∀ (F : Test A D (k+1) → ℝ) (v : Test A D k → ℝ) (p : D → ℝ) (d : ℝ),
      (∀ k, F (.ask a k) = d + ∑ z, p z * v (k z)) →
      e.avg F = d + ∑ z, p z * (if z ∈ s then (f z).avg v else v (g z)) := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨(Test.ask a g).pure,fun F v p d h => ?_⟩
    change F (.ask a g) = _; simpa using h g
  | @insert i s hi ih =>
    choose E hE using fun t => ih (Function.update g i t)
    refine ⟨(f i).bind E,fun F v p d h => ?_⟩
    change (f i).avg (fun t => (E t).avg F) = _
    simp only [fun t => hE t F v p d h]
    have add (u v : Test A D k → ℝ) : (f i).avg (fun t => u t + v t) = (f i).avg u + (f i).avg v := map_add _ _ _
    have sum (u : D → Test A D k → ℝ) : (f i).avg (fun t => ∑ z, u z t) = ∑ z, (f i).avg (u z) := by
      rw [← map_sum]; congr; ext; simp
    rw [add,avg_const,sum]
    congr 1; apply sum_congr rfl; intro z _
    by_cases hz : z = i
    · subst z; simp only [hi,if_false,Function.update_self,mem_insert_self,if_true]
      exact map_smul (f i).avg (p i) v
    · simp only [Function.update_of_ne hz,avg_const,mem_insert,hz,false_or]

theorem observe (a : A) (f : D → Experiment A D k) :
    ∃ e : Experiment A D (k+1), ∀ p,
      calls e p = 1 + ∑ z, p a z * calls (f z) p ∧ report e p = ∑ z, p a z * report (f z) p := by
  obtain ⟨e,h⟩ := product a f univ (fun _ => .stop false)
  refine ⟨e,fun p => ⟨?_,?_⟩⟩
  · simpa only [calls,mem_univ,if_true] using h (time p) (time p) (p a) 1 (fun g => by rw [time])
  · simpa only [report,mem_univ,if_true,zero_add] using h (win p) (win p) (p a) 0 (fun g => by rw [win,zero_add])

variable [Fintype X] [Fintype G]

/-- One categorical turn with an arbitrary compiled continuation. -/
theorem bind_turn {p : G → ℝ} {q : X → ℝ} (hp : p ∈ stdSimplex ℝ G) (hq : q ∈ stdSimplex ℝ X)
    (e : Turn X G D → Experiment (X × Option G) D k)
    (he : ∀ o K y, Valid K y → calls (e o) (law K y) = k) :
    ∃ E : Experiment (X × Option G) D (k+1), ∀ K y, Valid K y →
      calls E (law K y) = ↑(k+1) ∧ report E (law K y) =
        ∑ o, play K y (fun _ => p) (fun _ => q) [] o * report (e o) (law K y) := by
  let a (x : X) (g : G) (b : Bool) := (x,if b then some g else none)
  choose E hE using fun x g b => observe (a x g b) (fun z => e (x,g,b,z))
  have fair : (fun _ : Bool => (1/2:ℝ)) ∈ stdSimplex ℝ Bool := ⟨by intro; norm_num,by simp⟩
  refine ⟨draw hq (fun x => draw hp fun g => draw fair (E x g)),fun K y V => ⟨?_,?_⟩⟩
  · have c (x g b) : calls (E x g b) (law K y) = ↑k+1 := by
      rw [(hE x g b _).1]
      simp only [fun o => he o K y V,← sum_mul,(V _).2,one_mul,add_comm]
    unfold calls at *
    simp only [draw_avg,c,← sum_mul,fair.2,hp.2,hq.2,one_mul,Nat.cast_succ]
  · have w (x g b) : report (E x g b) (law K y) =
        ∑ z, (if b then K g x z else y x z) * report (e (x,g,b,z)) (law K y) := by
      rw [(hE x g b _).2]; cases b <;> rfl
    unfold report at *
    simp only [draw_avg,w,Fintype.sum_prod_type,play,mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun g _ => sum_congr rfl fun b _ => sum_congr rfl fun z _ => by ring

theorem realize (T : ℕ) (p : List (Turn X G D) → G → ℝ) (q : List (Turn X G D) → X → ℝ)
    (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hq : ∀ h, q h ∈ stdSimplex ℝ X)
    (f : List (Turn X G D) → Bool) :
    ∃ e : Experiment (X × Option G) D T, ∀ K y, Valid K y →
      calls e (law K y) = T ∧ report e (law K y) = tree (play K y p q) (fun h => if f h then 1 else 0) T [] := by
  generalize ([] : List (Turn X G D)) = h
  induction T generalizing h with
  | zero =>
    refine ⟨(Test.stop (f h)).pure,fun K y _ => ?_⟩
    simp [calls,report,Test.pure,time,win,tree]
  | succ T ih =>
    choose e he using ih
    obtain ⟨E,hE⟩ := bind_turn (hp h) (hq h) (fun o => e (o::h)) (fun o K y V => (he (o::h) K y V).1)
    refine ⟨E,fun K y V => ⟨(hE K y V).1,?_⟩⟩
    rw [(hE K y V).2,tree]
    exact sum_congr rfl fun o _ => congrArg (_ * ·) (he (o::h) K y V).2

#print axioms realize
end
end TransportGame.Categorical
