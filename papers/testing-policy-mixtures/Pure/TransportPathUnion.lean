import Pure.TransportOneRowGap
import Pure.TransportEnergyEvent
import Pure.TransportLaw
import Pure.TransportCollisions

/-! The six ways a low charged gain can occur on a far row. -/
namespace TransportGame.Pool.OneRow
open Finset Real Crossing Physical Reserve Categorical Compensated
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [Fintype G] {M T : ℕ}
  {P : G → D → ℝ} {y : D → ℝ} {z ε : ℝ}

def tilt (T : ℕ) (z : ℝ) := √z/√T

theorem tilt_abs (hz : 1 ≤ z) (ht : z ≤ T) : |tilt T z| ≤ 1 := by
  have zp : 0 < z := by linarith
  have tp : 0 < (T:ℝ) := by linarith
  rw [tilt,abs_of_nonneg (by positivity),div_le_one (by positivity)]; exact sqrt_le_sqrt ht

private theorem tilt_cost {v b : ℝ} (hz : 1 ≤ z) (ht : z ≤ T) (hb : b < 9*T) (hv : 10*√T*√z ≤ v) :
    z+(tilt T z)^2*b ≤ tilt T z*v := by
  have zp : 0 < z := by linarith
  have tp : 0 < (T:ℝ) := by linarith
  have a : 0 ≤ tilt T z := by unfold tilt; positivity
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hb.le (sq_nonneg _)) z)
    (le_trans ?_ (mul_le_mul_of_nonneg_left hv a))
  unfold tilt; rw [div_pow,sq_sqrt zp.le,sq_sqrt tp.le]; field_simp; nlinarith only [sq_sqrt zp.le]

def high (M T : ℕ) (z : ℝ) (y : D → ℝ) (ref : D → Word (M*(M*T)+1)) (x : Full D M (M*T)) :=
  let r := 1/(M:ℝ)^2
  3*√T*√z+Fintype.card D*r+3*((M*(M*T):ℕ):ℝ)*r^2 ≤
  energy (gradients ref) (fun i => cnt (stock x (M*T) i))-nullMean (M*(M*T)) r y (gradients ref)

def jumpRisk (M T : ℕ) (z : ℝ) (y : D → ℝ) (ref : D → Word (M*(M*T)+1)) (fb : ℕ → D) (x : Full D M (M*T))
    (h : Clock.History G D) :=
  let e := Reserve.aux ref fb x
  admissible x ∧ cleanPath x h ∧ z+(tilt T z)^2*total (pathBudget x) h ≤
      tilt T z*(potential e h-potential (G:=G) e []-total (gain e) h-total (pathDrift ref fb y x) h)

def issue (T : ℕ) (x : Full D M (M*T)) (h : Clock.History G D) :=
  ¬(admissible x ∧ cleanPath x h) ∨ 9*(T:ℝ) ≤ total (pathBudget x) h

private theorem union6 {a b c d e f : Prop} {u v : ℝ} [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable e] [Decidable f] (w : u < v → ¬a → ¬b → ¬c → ¬d → ¬e → f) :
    (if u < v then (1:ℝ) else 0) ≤ (if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)+
      (if d then 1 else 0)+(if e then 1 else 0)+(if f then 1 else 0) := by
  have k (p : Prop) [Decidable p] : (0:ℝ) ≤ if p then 1 else 0 := by split <;> norm_num
  have A := k a; have B := k b; have C := k c; have D := k d; have E := k e; have F := k f
  split
  · rename_i l
    by_cases x : a; · rw [if_pos x]; linarith
    by_cases y : b; · rw [if_pos y]; linarith
    by_cases z : c; · rw [if_pos z]; linarith
    by_cases p : d; · rw [if_pos p]; linarith
    by_cases q : e; · rw [if_pos q]; linarith
    rw [if_pos (w l x y z p q)]; linarith
  · linarith


theorem path_cover (hm : 4 ≤ (M:ℝ)) (hz : 1 ≤ z) (ht : z ≤ T)
    (price : funded (Fintype.card G) (Fintype.card D) ε T z)
    (hd : (Fintype.card D:ℝ) ≤ M) (mesh : (Fintype.card D+T+1:ℝ)*T/M ≤ exp (-z))
    (P : G → D → ℝ) (y : D → ℝ) (ref : D → Word (M*(M*T)+1)) (fb : ℕ → D) (x : Full D M (M*T))
    (p : Clock.History G D → G → ℝ) (h : Clock.History G D) :
    let e := Reserve.aux ref fb x
    pass G T z (total (gain e) h) ≤ Slots.mark (poor M T z ε P y e p) h+
      Slots.mark (fun h => 4*√T*√z ≤ total (surprise M P p (gradAt e)) h) h+
      Slots.mark (high M T z y ref) x + Slots.mark (issue T x) h +
      Slots.mark (fun h => Reserve.budget G M (M*T) z ≤ total (pathDrift ref fb y x) h) h+
      Slots.mark (jumpRisk M T z y ref fb x) h := by
  intro e; unfold pass Slots.mark; apply union6; intro gl po su hi is dr
  obtain ⟨ok,bd⟩ := not_or.mp is
  obtain ⟨ad,cl⟩ := not_not.mp ok
  refine ⟨ad,cl,tilt_cost hz ht (lt_of_not_ge bd) ?_⟩
  have lo := lt_of_not_ge (fun l => po ⟨l,lt_of_not_ge su⟩)
  have start : potential (G:=G) e [] = energy (gradients ref) (fun i => cnt (stock x (M*T) i)) := by
    unfold potential; congr 1; funext i; simp [values,e,Reserve.aux,seen]
  have d := gap G D hm hz ht price hd mesh
  change target G M T z ε y ref < potential e h at lo
  unfold target at lo; unfold high at hi; dsimp only at hi
  change 10*√T*√z ≤ potential e h-potential (G:=G) e []-total (gain e) h-total (pathDrift ref fb y x) h
  linarith only [gl,lo,hi,dr,start,d]

#print axioms path_cover
end
end TransportGame.Pool.OneRow
