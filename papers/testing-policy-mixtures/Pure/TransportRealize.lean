import Pure.TransportPlay
import Pure.ControlledBandit
import Pure.ControlledExtract

/-! One game turn costs exactly one Bernoulli reset. Select live or supplied
with equal probability and complement the appropriate outcome. Compile both
players' adaptive strategies into a single private-random-tape experiment. -/
namespace TransportGame
open Controlled Controlled.Bandit Controlled.Experiment Finset
noncomputable section
variable {A B I X G : Type} {k : ℕ}

def draw [Fintype I] {p : I → ℝ} (h : p ∈ stdSimplex ℝ I) (f : I → Experiment A B k) :
    Experiment A B k where
  avg := ∑ i, p i • (f i).avg
  pos v hv := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact sum_nonneg fun i _ => mul_nonneg (h.1 i) ((f i).pos v hv)
  total := by simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Experiment.total,mul_one,h.2]

theorem draw_avg [Fintype I] {p : I → ℝ} (h : p ∈ stdSimplex ℝ I) (f : I → Experiment A B k)
    (v : Test A B k → ℝ) : (draw h f).avg v = ∑ i, p i * (f i).avg v := by
  simp [draw,LinearMap.sum_apply]

private theorem branches (a : A) (l r : Experiment A Bool k) (p : A → ℝ)
    (f : Test A Bool k → ℝ) (d : ℝ) (F : Test A Bool (k+1) → ℝ)
    (hf : ∀ g, F (.ask a g) = d + Coin.mix (p a) (f (g true)) (f (g false))) :
    (observe a l r).avg F = d + Coin.mix (p a) (l.avg f) (r.avg f) := by
  change l.avg (fun t => r.avg (fun s => F (.ask a fun b => if b then t else s))) = _
  simp only [hf,if_true,Bool.false_eq_true,if_false,Coin.mix]
  have sum {E : Experiment A Bool k} (u v : Test A Bool k → ℝ) :
      E.avg (fun t => u t + v t) = E.avg u + E.avg v := map_add _ _ _
  have mul {E : Experiment A Bool k} (c : ℝ) (u : Test A Bool k → ℝ) :
      E.avg (fun t => c * u t) = c * E.avg u := map_smul E.avg c u
  simp_rw [sum,avg_const,mul]

private def query (r : X × Bool) (g : G) (f : Bool → Experiment (X × Option G) Bool k) :=
  randomize (x := 1/2) (by norm_num) (by norm_num)
    (observe (r.1,some g) (f r.2) (f (!r.2))) (observe (r.1,none) (f (!r.2)) (f r.2))

private theorem query_win (r : X × Bool) (g : G) (f : Bool → Experiment (X × Option G) Bool k)
    (K : G → X → ℝ) (y : X → ℝ) :
    report (query r g f) (law K y) = Coin.mix (score K y r g)
      (report (f true) (law K y)) (report (f false) (law K y)) := by
  have step (a) (l u : Experiment (X × Option G) Bool k) :=
    branches a l u (law K y) (win (law K y)) 0 (win (law K y)) (fun _ => by rw [win,zero_add])
  simp only [report,query,randomize,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,step,zero_add]
  rcases r with ⟨x,_|_⟩ <;> simp [law,score,entry,Coin.mix] <;> ring

private theorem query_calls (r : X × Bool) (g : G) (f : Bool → Experiment (X × Option G) Bool k)
    (p : X × Option G → ℝ) (hf : ∀ b, calls (f b) p = k) : calls (query r g f) p = ↑k+1 := by
  have step (a) (l u : Experiment (X × Option G) Bool k) :=
    branches a l u p (time p) 1 (time p) (fun _ => by rw [time])
  unfold calls at *
  simp only [query,randomize,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,step,hf,Coin.mix]; ring

variable [Fintype X] [Fintype G]

/-- The compiled auditor is independent of the unknown probabilities, and
matches the play-tree law for all channels at once. -/
theorem realize (T : ℕ) (p : List (Turn X G) → G → ℝ) (q : List (Turn X G) → X × Bool → ℝ)
    (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hq : ∀ h, q h ∈ stdSimplex ℝ (X × Bool))
    (f : List (Turn X G) → Bool) :
    ∃ e : Experiment (X × Option G) Bool T, ∀ K y,
      calls e (law K y) = T ∧ report e (law K y) = tree (play K y p q) (fun h => if f h then 1 else 0) T [] := by
  generalize ([] : List (Turn X G)) = h
  induction T generalizing h with
  | zero =>
    refine ⟨(Test.stop (f h)).pure,fun K y => ?_⟩
    simp [calls,report,Test.pure,time,win,tree]
  | succ T ih =>
    choose e he using ih
    let next (r : X × Bool) (g : G) (b : Bool) := e ((r,g,b)::h)
    let go (r : X × Bool) (g : G) := query r g (next r g)
    refine ⟨draw (hq h) (fun r => draw (hp h) (go r)),fun K y => ⟨?_,?_⟩⟩
    · have c (r) (g) : calls (go r g) (law K y) = ↑T+1 :=
        query_calls r g (next r g) _ (fun b => (he _ K y).1)
      unfold calls at *
      simp only [draw_avg,c,← sum_mul,(hp h).2,(hq h).2,one_mul,Nat.cast_succ]
    · have w (r) (g) : report (go r g) (law K y) = Coin.mix (score K y r g)
          (tree (play K y p q) (fun h => if f h then 1 else 0) T ((r,g,true)::h))
          (tree (play K y p q) (fun h => if f h then 1 else 0) T ((r,g,false)::h)) := by
        unfold go; rw [query_win]; simp only [next,fun h => (he h K y).2]
      unfold report at *
      simp only [draw_avg,w,tree,Fintype.sum_prod_type,Fintype.sum_bool,play,if_true,Bool.false_eq_true,if_false]
      simp only [mul_sum,Coin.mix,mul_add,mul_assoc]

#print axioms realize
end
end TransportGame
