import Pure.TransportDisclose
import Pure.TransportFitRegret
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical Compensated
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] {M H : ℕ}
variable (ref : D → Word (M*H+1)) (fb : ℕ → D) {x : Full D M H}

def cleanTick (u : Address D M H → Bool) (o : Option (G × D)) : Prop :=
  (∀ i, u i = false) ∨ (o = none ∧ ∃ i, ∀ j, u j = decide (j = i))

theorem allowed_tick (ok : admissible x) (h : Clock.History G D) (o : Option (G × D))
    (hc : cleanTick (removals x (H-h.length)) o) :
    allowed (aux ref fb x) (fun i : Address D M H => i.2.1) h o
      (Option.elim · o.isSome (removals x (H-h.length))) := by
  have sub : H-(h.length+1) = H-h.length-1 := by omega
  rcases hc with hz | ⟨rfl,i,hi⟩
  · left; refine ⟨?_,hz,rfl⟩; simp only [aux,sub]; exact stock_zero ok hz
  · right; refine ⟨rfl,rfl,i,by simpa using hi i,fun j hj => by simpa [hj] using hi j,?_,?_⟩
    · simp only [aux]; have b := stock_single ok hi i.2.1; simp at b; omega
    · funext a; simp only [aux,sub]; have b := stock_single ok hi a
      by_cases e : a = i.2.1
      · subst a; rw [Function.update_self]; simp at b; omega
      · rw [Function.update_of_ne e]; simpa [Ne.symm e] using b
#print axioms allowed_tick

def mass (x : Full D M H) (r : ℕ) (f : D → ℝ) := ∑ a, (cnt (stock x r a):ℝ)/(r:ℝ)*f a

theorem removal_mean (ok : admissible x) (r : ℕ) (f : D → ℝ) :
    (∑ i, avg (tickLaw x r i) (fun b => if b then f i.2.1 else 0)) = mass x r f := by
  unfold mass
  simp only [avg,Fintype.sum_bool,tickLaw,bit,↓reduceIte,div_mul_eq_mul_div,← sum_div]
  rw [stock_sum ok]; simp only [sum_div]; apply sum_congr rfl; intro i _
  cases e : alive (x i) r <;> simp [hit]; ring

def removeX (f : D → ℝ) (i : Address D M H) (b : Bool) := if b then f i.2.1 else 0

theorem removal_mgf (ok : admissible x) {r : ℕ} (hr : 0 < r) (f : D → ℝ) (hf : ∀ a, |f a| ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1) (keep : (Address D M H → Bool) → ℝ) (hk : ∀ u, keep u ∈ Set.Icc (0:ℝ) 1) :
    avg (joint (tickLaw x r)) (fun u => keep u * exp (t * (∑ i, removeX f i (u i)) -
      (t * mass x r f + t^2 * mass x r (fun _ => 1)))) ≤ 1 := by
  have hb (i : Address D M H) (b) : |t * removeX f i b| ≤ 1 := by
    cases b
    · simp [removeX]
    · rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg _) (hf _)
  have m := product_mgf _ (tick_mem x hr) _ t hb keep (fun u => (hk u).2)
  refine le_trans (avg_le (joint_mem (tick_mem x hr)) ?_) m
  intro u; apply mul_le_mul_of_nonneg_left _ (hk u).1; apply exp_le_exp.mpr
  apply sub_le_sub_left; rw [← removal_mean ok r f]; apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); rw [← removal_mean ok]; apply sum_le_sum
  intro i _; apply avg_le (tick_mem x hr i); intro b; cases b
  · simp [removeX]
  · simp only [removeX,↓reduceIte]; nlinarith [sq_abs (f i.2.1),hf i.2.1,abs_nonneg (f i.2.1)]
#print axioms removal_mgf

def fresh (f : D → ℝ) (i : Bool × D) := if i.1 then f i.2 else 0

theorem fresh_mean (p : ℝ) (y f : D → ℝ) : avg (pair (bit p) y) (fresh f) = p * avg y f := by
  simp [avg,pair,fresh,bit,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem insertion_mgf {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D)
    (f : D → ℝ) (hf : ∀ a, |f a| ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    avg (pair (bit p) y) (fun i => exp (t * fresh f i - (t * (p * avg y f) + t^2 * p))) ≤ 1 := by
  have hw := pair_mem (valid hp) hy
  have hb (i : Bool × D) : |t * fresh f i| ≤ 1 := by
    rw [abs_mul]; apply mul_le_one₀ ht (abs_nonneg _); unfold fresh; split
    · exact hf _
    · simp
  refine le_trans (avg_le hw ?_) (mgf hw _ hb)
  intro i; apply exp_le_exp.mpr; apply sub_le_sub_left; rw [fresh_mean]; apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans (b := avg (pair (bit p) y) (fresh (fun _ => 1))) (avg_le hw ?_) ?_
  · intro j; unfold fresh; split
    · nlinarith [sq_abs (f j.2),hf j.2,abs_nonneg (f j.2)]
    · simp
  · rw [fresh_mean,avg_const hy,mul_one]
#print axioms insertion_mgf

theorem contract {r : ℕ} (hr : 0 < r) (le : r ≤ H) (hm : 1 ≤ (M:ℝ))
    {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D)
    (F : Full D M H → (Address D M H → Bool) → ℝ) (B : Full D M H → ℝ)
    (blind : ∀ x z, past r x z → F x = F z)
    (step : ∀ x, avg (joint (tickLaw x r)) (F x) ≤ B x) :
    avg (joint (markedLaw M H y)) (fun x => F x (removals x r)) ≤ avg (joint (markedLaw M H y)) B := by
  rw [disclose y hr le F blind]; exact avg_le (joint_mem (marked_mem hm (hr.trans_le le) hy)) step

theorem joint_mgf (ok : admissible x) {r : ℕ} (hr : 0 < r)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D)
    (f g : D → ℝ) (hf : ∀ a, |f a| ≤ 1) (hg : ∀ a, |g a| ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    avg (joint (tickLaw x r)) (fun u => avg (pair (bit p) y) (fun i =>
      exp (t * ((∑ j, removeX f j (u j)) + fresh g i - (mass x r f + p * avg y g)) -
        t^2 * (mass x r (fun _ => 1) + p)))) ≤ 1 := by
  refine le_trans (avg_le (joint_mem (tick_mem x hr)) ?_)
    (removal_mgf ok hr f hf t ht (fun _ => 1) (by intro; exact ⟨zero_le_one,le_rfl⟩))
  intro u
  let A := t * (∑ j, removeX f j (u j)) - (t * mass x r f + t^2 * mass x r (fun _ => 1))
  simp only [one_mul]
  refine le_trans (b := exp A * avg (pair (bit p) y) (fun i => exp (t * fresh g i - (t * (p * avg y g) + t^2 * p)))) ?_
    (mul_le_of_le_one_right (exp_pos _).le (insertion_mgf hp hy g hg t ht))
  rw [← avg_scale _ (exp A)]; apply avg_le (pair_mem (valid hp) hy); intro i
  rw [← exp_add]; apply le_of_eq; congr 1; unfold A; ring
#print axioms joint_mgf

def plus (e : Aux D (M*H)) (h : Clock.History G D) (a : D) := gradAt e a (values e h a)
def minus (e : Aux D (M*H)) (h : Clock.History G D) (a : D) := -gradAt e a (values e h a - 1)

theorem clean_jump (ok : admissible x) (h : Clock.History G D) (o : Option (G × D))
    (hc : cleanTick (removals x (H-h.length)) o) :
    let e := aux ref fb x
    jump (potential e) (gain e) h o = (∑ j, removeX (minus (M:=M) (H:=H) e h) j (removals x (H-h.length) j)) +
      fresh (plus (M:=M) (H:=H) e h) (o.isSome,fb h.length) := by
  dsimp only
  rw [local_step _ _ _ _ _ (allowed_tick ref fb ok h o hc), Fintype.sum_option, add_comm]
  rfl
#print axioms clean_jump

def cleanPath (x : Full D M H) : Clock.History G D → Prop
  | [] => True
  | o::h => cleanPath x h ∧ cleanTick (removals x (H-h.length)) o

def pathDrift (y : D → ℝ) (x : Full D M H) (h : Clock.History G D) (_ : Option (G × D)) :=
  mass x (H-h.length) (minus (aux ref fb x) h) + 1/(M:ℝ) * avg y (plus (aux ref fb x) h)

def pathBudget (x : Full D M H) (h : Clock.History G D) (_ : Option (G × D)) :=
  mass x (H-h.length) (fun _ => 1) + 1/(M:ℝ)

variable [Fintype G] {P : G → D → ℝ} {policy : Clock.History G D → G → ℝ}

theorem step_bit (hp : ∀ h, policy h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (m : ℕ) (h : Clock.History G D) (F : Bool → ℝ) :
    Clock.step m P policy h (fun o => F o.isSome) = avg (bit (1/(m:ℝ))) F := by
  unfold Clock.step
  simp only [Option.isSome_some,Option.isSome_none,avg_const (Clock.label_mem hp hP h _),← sum_mul,← sum_div,(Clock.mix_mem hp hP h).2]
  simp [avg,bit,add_comm]

theorem pair_step (hp : ∀ h, policy h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (m : ℕ) (h : Clock.History G D) (y : D → ℝ) (F : Bool × D → ℝ) :
    avg y (fun a => Clock.step m P policy h (fun o => F (o.isSome,a))) = avg (pair (bit (1/(m:ℝ))) y) F := by
  have e (a : D) := step_bit hp hP m h (fun b => F (b,a))
  simp only [e,avg,pair,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro b _; apply sum_congr rfl; intros; ring
#print axioms pair_step
