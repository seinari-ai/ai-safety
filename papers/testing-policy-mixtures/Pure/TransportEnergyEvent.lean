import Pure.TransportEndpointEvent
import Pure.TransportJoint

/-! The bad final-potential event, after the physical martingale has been
removed, has a uniform conditional bound shared by all reserve histories. -/
namespace TransportGame.Pool.OneRow
open Finset Real Crossing Compensated Physical Reserve Categorical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] {M T n : ℕ}
    {P : G → D → ℝ} {y : D → ℝ} {z ε : ℝ}

def gradients (ref : D → Word (n+1)) (i : D) := grad (cnt (ref i))

def lowRate (M T : ℕ) (z ε : ℝ) (P : G → D → ℝ) (y : D → ℝ) (ref : D → Word (M*(M*T)+1)) :=
  avg (words M (M*(M*T)) D) (fun t => if low M T z ε P y (fun i => (ref i,t i)) then 1 else 0)

def target (G : Type) [Fintype G] (M T : ℕ) (z ε : ℝ) (y : D → ℝ) (ref : D → Word (M*(M*T)+1)) :=
  nullMean (M*(M*T)) (1/(M:ℝ)^2) y (gradients ref)+2*goal G D T z ε-9*√T*√z-
    ((M*T:ℕ):ℝ)*((Fintype.card D+4:ℝ)/(M:ℝ)^2)

def poor (M T : ℕ) (z ε : ℝ) (P : G → D → ℝ) (y : D → ℝ) (e : Aux D (M*(M*T))) (p : Clock.History G D → G → ℝ)
    (h : Clock.History G D) := potential e h ≤ target G M T z ε y e.ref ∧ total (surprise M P p (gradAt e)) h < 4*√T*√z

theorem expectation {I : Type} [Fintype I] (w f g : I → ℝ) :
    avg w (fun x => f x+g x) = avg w f+avg w g := by simp only [avg,mul_add,sum_add_distrib]

private theorem cover {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (h : a → ¬c → ¬d → b) : (if a then (1:ℝ) else 0) ≤ (if b then 1 else 0)+(if c then 1 else 0)+(if d then 1 else 0) := by
  split_ifs <;> first | norm_num1; done | tauto

omit [Nonempty G] in
theorem poor_bound (hm : 1 ≤ (M:ℝ)) (hd : (Fintype.card D:ℝ) ≤ M) (hz : 1 ≤ z) (ht : z ≤ T)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (ε : ℝ)
    (ref : D → Word (M*(M*T)+1)) (fb : ℕ → D) (x : Full D M (M*T))
    {p : Clock.History G D → G → ℝ} (hp : ∀ h, p h ∈ stdSimplex ℝ G) :
    Clock.physical M P p (Slots.mark (poor M T z ε P y (aux ref fb x) p)) (M*T) [] ≤
      lowRate M T z ε P y ref+2*exp (-z)+2*(Fintype.card D+1:ℝ)*((M*T:ℕ):ℝ)/M^2 := by
  let n := M*(M*T)
  let g := gradients ref
  let r := 1/(M:ℝ)^2
  let V := nullCount n y
  let B := fun u : D → Word n => if low M T z ε P y (fun i => (ref i,u i)) then (1:ℝ) else 0
  let A := fun u : D → Word n => if 3*√T*√z ≤ nullMean n r y g-energy g (fun i => prior (u i) (V i)) then (1:ℝ) else 0
  let C := fun u : D → Word n => if 2*√T*√z ≤ ∑ i, noise r (g i) (u i) (V i) then (1:ℝ) else 0
  have hg (i j) : |g i j| ≤ 1 := grad_abs _ _
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold r; positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ hm)⟩
  have mass : (n:ℝ)*r ≤ T := by unfold n r; push_cast; field_simp; exact le_rfl
  have l := null_lower hr hy hz ht g hg mass
  have a := null_noise hr hz ht g hg (null_len hy n) ((null_mass hr.1 hy n).trans mass)
  refine le_trans (Clock.pull hp hP hm hd _ (fun _ => by unfold Slots.mark; split <;> norm_num) _
    (fun u => B u+A u+C u) (by intro u; unfold B A C; split_ifs <;> norm_num) ?_) (add_le_add_left ?_ _)
  · intro w h v len
    let t := fun i j => w (i,j)
    let N := Clock.cursor M P p h
    have post : potential (aux ref fb x) h = energy g (fun i => prior (t i) (N i)) := by
      have empty (i : D) : cnt (stock x 0 i) = 0 := by simp [stock,join,current,alive,cnt]
      unfold potential; congr 1; funext i; simp only [values,Reserve.aux,len,Nat.sub_self,empty,Nat.add_zero]; exact v.seen_eq hp hP len.le i
    have comp := viable_noise hm hp hP g hg v len.le
    rw [len] at comp
    have eq := Physical.endpoint (intensity M) (fun i => (ref i,t i)) V N
    have rp : 2*intensity M = r := by unfold intensity r; ring
    simp only [rp] at eq
    change energy g (fun i => prior (t i) (N i)) - energy g (fun i => prior (t i) (V i)) =
      2*(∑ i, Crossing.score (intensity M) (V i) (ref i,t i) (N i))+balance M P p g w h - ∑ i, noise r (g i) (t i) (V i) at eq
    have bad : (∑ i, Crossing.score (intensity M) (V i) (ref i,t i) (N i)) ≤ goal G D T z ε → low M T z ε P y (fun i => (ref i,t i)) := by
      intro s; refine ⟨Clock.scaled M p h,Clock.scaled_nonneg M hp h,Clock.scaled_sum hp hm len,?_⟩
      simp_rw [Clock.scaled_slot hm]; exact s
    change _ ≤ B t+A t+C t
    unfold Slots.mark B A C; apply cover; intro k aa cc
    apply bad; obtain ⟨k,d⟩ := k; rw [post] at k
    change energy g _ ≤ nullMean n r y g+2*goal G D T z ε-9*√T*√z-_ at k
    change total (surprise M P p g) h < _ at d
    linarith only [k,d,aa,cc,eq,comp]
  · rw [expectation,expectation]; change avg (words M n D) B+avg (words M n D) A+avg (words M n D) C ≤ avg (words M n D) B+2*exp (-z)
    linarith only [show avg (words M n D) A ≤ exp (-z) from l,show avg (words M n D) C ≤ exp (-z) from a]

#print axioms poor_bound
end
end TransportGame.Pool.OneRow
