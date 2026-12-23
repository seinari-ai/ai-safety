import Pure.TransportLazyCompile
import Pure.TransportCompileReserve
import Pure.TransportRead

/-! The same statistic and query budget on both sides of the one-row test.
The reference sampler exposes counts, so the experiment reconstructs any word
of that count. The actual policy and gain depend on nothing else in the word. -/
namespace TransportGame.Pool.OneRow
open Finset Real Controlled Categorical Physical Reserve Crossing
open scoped Classical
noncomputable section
variable {X G D : Type} [Fintype G] [Nonempty G] [Fintype D] [DecidableEq D]
  {M T : ℕ} {z ε δ B : ℝ} {P : G → D → ℝ} {y : D → ℝ}

def pass (G : Type) [Fintype G] (T : ℕ) (z t : ℝ) := if t < 32*√(Fintype.card G*T*z) then (1:ℝ) else 0

def given (M T : ℕ) (z : ℝ) (feed : (Fin (M*T) → D) → ℕ → D) (P : G → D → ℝ) (y : D → ℝ)
    (ref : D → Word (M*(M*T)+1)) (x : Full D M (M*T)) :=
  avg (iid y (M*T)) (fun u => Clock.physical M P (learn (eta T) (gamma G T z) (aux ref (feed u) x))
    (fun h => pass G T z (total (gain (aux ref (feed u) x)) h)) (M*T) [])

def idealAccept (M T : ℕ) (z : ℝ) (feed : (Fin (M*T) → D) → ℕ → D) (P : G → D → ℝ) (y : D → ℝ) :=
  avg (joint (refLaw M (M*T) y)) (fun ref => avg (joint (markedLaw M (M*T) y)) (given M T z feed P y ref))

omit [Nonempty G] [DecidableEq D] in
private theorem complement {p : Clock.History G D → G → ℝ} (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (M k : ℕ) (f : Clock.History G D → ℝ) (h : Clock.History G D) :
    Clock.physical M P p (fun s => 1-f s) k h = 1-Clock.physical M P p f k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [Clock.physical,Clock.step,ih,avg,mul_sub,mul_one,sum_sub_distrib,(Clock.label_mem hp hP _ _).2]
    rw [show (∑ a, Clock.mix P p h a / (M:ℝ)) = 1/M by simp only [div_eq_mul_inv,← sum_mul,(Clock.mix_mem hp hP h).2]]
    ring

omit [DecidableEq D] in
private theorem fixed (feed : (Fin (M*T) → D) → ℕ → D) (P : G → D → ℝ) (y : D → ℝ)
    (ref : D → Word (M*(M*T)+1)) (x : Full D M (M*T)) (b : ℕ → D) :
    given M T z feed P y ref x = avg (iid y (M*T)) (fun u => Clock.physical M P
      (learn (eta T) (gamma G T z) (aux ref b x)) (fun h => pass G T z
        (total (gain {(aux ref b x) with feedback := feed u}) h)) (M*T) []) := by
  unfold given; apply congrArg (avg _); funext u
  rw [show aux ref (feed u) x = {(aux ref b x) with feedback := feed u} from rfl,learn_feedback]

private theorem positive (hm : 1 ≤ (M:ℝ)) (hz : 1 ≤ z) (hT : z ≤ T) : 0 < M*T := by
  have a : 0 < M := by exact_mod_cast (zero_lt_one.trans_le hm)
  have b : 0 < T := by exact_mod_cast (zero_lt_one.trans_le (hz.trans hT))
  exact Nat.mul_pos a b

theorem accept_fit (hm : 1 ≤ (M:ℝ)) (hz : 1 ≤ z) (hT : z ≤ T) (feed : (Fin (M*T) → D) → ℕ → D)
    (hfeed : ∀ u (i : Fin (M*T)), feed u i.val = u i) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (hy : y ∈ stdSimplex ℝ D) {q : G → ℝ} (hq : q ∈ stdSimplex ℝ G) (fit : ∀ a, ∑ g, q g*P g a = y a) :
    1-exp (-z) ≤ idealAccept M T z feed P y := by
  have hD : Nonempty D := by by_contra! h; have := hy.2; simp at this
  have lower {I : Type} [Fintype I] {w f : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (h : ∀ i, 1-exp (-z) ≤ f i) :
      1-exp (-z) ≤ avg w f := (avg_const hw _).symm.le.trans (avg_le hw h)
  refine lower (joint_mem (ref_mem hm (M*T) y)) fun ref => lower (joint_mem (marked_mem hm (positive hm hz hT) hy)) fun x => ?_
  let b := fun _ : ℕ => Classical.choice hD
  let e := aux ref b x
  let t := 32*√(Fintype.card G*T*z)
  let reject (u : Fin (M*T) → D) (h : Clock.History G D) := if t ≤ total (gain {e with feedback := feed u}) h then (1:ℝ) else 0
  have eq (u : Fin (M*T) → D) (h : Clock.History G D) :
      pass G T z (total (gain {e with feedback := feed u}) h) = 1-reject u h := by
    unfold pass reject t; split_ifs <;> first | norm_num1; done | linarith
  rw [fixed feed P y ref x b]
  have tail := fit_tail hm hz hT hq hP hy fit e feed hfeed
  have hw : iid y (M*T) ∈ stdSimplex ℝ _ := joint_mem fun _ => hy
  have id (f : (Fin (M*T) → D) → ℝ) : avg (iid y (M*T)) (fun u => 1-f u) = 1-avg (iid y (M*T)) f := by
    simp only [avg,mul_sub,mul_one,sum_sub_distrib,hw.2]
  unfold e at eq
  simp_rw [eq,complement (fun h => (learn_mem _ _ _ h).1) hP]
  rw [id]; exact sub_le_sub_left tail _

omit [DecidableEq D] in
private theorem read_counts (M T : ℕ) (z : ℝ) (feed : (Fin (M*T) → D) → ℕ → D) (P : G → D → ℝ) (y : D → ℝ)
    (ref : D → Word (M*(M*T)+1)) (x : Full D M (M*T)) :
    given M T z feed P y (fun a => Function.invFun cnt (cnt (ref a))) x = given M T z feed P y ref x := by
  let r : D → Word (M*(M*T)+1) := fun a => Function.invFun cnt (cnt (ref a))
  have hr (a : D) : cnt (r a) = cnt (ref a) := Function.invFun_eq ⟨ref a,rfl⟩
  have pol (u) : (learn (eta T) (gamma G T z) (aux r (feed u) x) : Clock.History G D → G → ℝ) =
      learn (eta T) (gamma G T z) (aux ref (feed u) x) := funext fun h => learn_congr _ _ h hr (fun _ _ => rfl)
  have val (u) : (gain (aux r (feed u) x) : Clock.History G D → Option (G × D) → ℝ) =
      gain (aux ref (feed u) x) := funext fun h => funext fun o => gain_congr h o hr rfl rfl
  change given M T z feed P y r x = _
  unfold given; simp_rw [pol,val]

variable [Nonempty D]

theorem compile (x : X) (hm : 1 ≤ (M:ℝ)) (ht : 0 < T) (z : ℝ) (feed : (Fin (M*T) → D) → ℕ → D)
    (hfeed : ∀ u (i : Fin (M*T)), feed u i.val = u i) :
    ∃ e : Experiment (X × Option G) D (12*T), ∀ w, (∀ a, w a ∈ stdSimplex ℝ D) →
      |report e w - idealAccept M T z feed (fun g => w (x,some g)) (w (x,none))| ≤
        2*exp (-(T:ℝ)) + Reserve.fee M (M*T) (Fintype.card D) := by
  let b := fun _ : ℕ => Classical.choice (inferInstance : Nonempty D)
  let r := fun (c : D → ℕ) a => Function.invFun (cnt (n:=M*(M*T)+1)) (c a)
  let e := fun c u => aux (M:=M) (H:=M*T) (r c) b u
  have u : Test01 (pass G T z) := by intro t; unfold pass; split <;> norm_num
  choose E hE using fun c s => compile_gain (G:=G) x hm (fun h => (learn_mem (eta T) (gamma G T z) (e c s) h).1) u (e c s) feed hfeed
  rw [show 12*T=8*T+4*T by ring]
  obtain ⟨out,hout⟩ := Reserve.compile (x,none) hm ht E
  refine ⟨out,fun w hw => ?_⟩
  let P := fun g => w (x,some g)
  let y := w (x,none)
  let F := fun c s => given M T z feed P y (r c) s
  have est (c s) : |report (E c s) w - F c s| ≤ exp (-(T:ℝ)) := by
    unfold F; rw [fixed feed P y (r c) s b]; exact hE c s w hw
  have hh : 0 < M*T := Nat.mul_pos (by exact_mod_cast (zero_lt_one.trans_le hm)) ht
  have d := ideal_close_of hm hh (hw (x,none)) est
  have eq : ideal M (M*T) y F = idealAccept M T z feed P y := by
    unfold ideal idealAccept; apply congrArg (avg _); funext ref; apply congrArg (avg _); funext s
    exact read_counts M T z feed P y ref s
  unfold y P at eq
  rw [eq] at d
  exact (abs_sub_le _ _ _).trans ((add_le_add (hout w hw) d).trans_eq (by ring))

omit [Nonempty D] [DecidableEq D] in
theorem calls_le {A : Type} {k : ℕ} (e : Experiment A D k) {w : A → D → ℝ} (hw : ∀ a, w a ∈ stdSimplex ℝ D) :
    calls e w ≤ k := by
  have h := e.pos ((fun _ => (k:ℝ)) - time w) (fun t => sub_nonneg.mpr (depth hw t))
  rw [map_sub,Experiment.avg_const] at h; exact sub_nonneg.mp h

theorem solve [Subsingleton X] (x : X) (hm : 1 ≤ (M:ℝ)) (hz : 1 ≤ z) (hT : z ≤ T)
    (feed : (Fin (M*T) → D) → ℕ → D) (hfeed : ∀ u (i : Fin (M*T)), feed u i.val = u i)
    (far : ∀ (P : G → D → ℝ) (y : D → ℝ), (∀ g, P g ∈ stdSimplex ℝ D) → y ∈ stdSimplex ℝ D →
      (∀ q ∈ stdSimplex ℝ G, ε ≤ tv (fun a => ∑ g, q g*P g a) y) → idealAccept M T z feed P y ≤ B)
    (yes : 3*exp (-z) + Reserve.fee M (M*T) (Fintype.card D) ≤ δ)
    (no : B+2*exp (-z) + Reserve.fee M (M*T) (Fintype.card D) ≤ δ) :
    ∃ e : Experiment (X × Option G) D (12*T), Categorical.Solves (Categorical.bounded e) ε δ (12*(T:ℝ)) := by
  have ht : 0 < T := by exact_mod_cast zero_lt_one.trans_le (hz.trans hT)
  obtain ⟨e,he⟩ := compile (G:=G) x hm ht z feed hfeed
  have price {w : X × Option G → D → ℝ} (hw : ∀ a, w a ∈ stdSimplex ℝ D) : calls e w ≤ 12*(T:ℝ) := by
    simpa using calls_le e hw
  have small := exp_le_exp.mpr (neg_le_neg hT)
  refine ⟨e,?_,?_⟩
  · rintro K y h ⟨q,hq,fit⟩
    refine ⟨bounded_converges e _,price h,?_⟩
    have lower := accept_fit hm hz hT feed hfeed (P:=fun g => K g x) (y:=y x) (fun g => h (x,some g)) (h (x,none)) hq (fit x)
    have lo := (abs_le.mp (he (Categorical.law K y) h)).1
    simp only [Categorical.law] at lo
    change 1-δ ≤ report e (Categorical.law K y)
    linarith only [lower,lo,small,yes]
  · intro K y h hf
    refine ⟨bounded_converges e _,price h,?_⟩
    have upper := far (fun g => K g x) (y x) (fun g => h (x,some g)) (h (x,none)) (by
      intro q hq; obtain ⟨i,hi⟩ := hf q hq; rwa [Subsingleton.elim i x] at hi)
    have hi := (abs_le.mp (he (Categorical.law K y) h)).2
    simp only [Categorical.law] at hi
    change report e (Categorical.law K y) ≤ δ
    linarith only [upper,hi,small,no]

#print axioms accept_fit
#print axioms compile
#print axioms solve
end
end TransportGame.Pool.OneRow
