import Pure.TransportCategoricalAudit
import Pure.TransportLower
import Pure.ControlledExtract

/-! Two distinct symbols preserve the entire binary promise problem,
including randomized tapes, truncation laws and expected sample budgets. -/
namespace TransportGame.Categorical
open Controlled Finset Real
open scoped Classical
noncomputable section
variable {A D X G : Type} [Fintype D] {k : ℕ} (i j : D)

def pair (p : ℝ) (d : D) := (if d = i then p else 0) + (if d = j then 1-p else 0)

theorem pair_law {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) : pair i j p ∈ stdSimplex ℝ D := by
  refine ⟨fun d => ?_,by simp [pair,sum_add_distrib]⟩
  unfold pair; split_ifs <;> linarith [h.1,h.2]

theorem pair_sum (p : ℝ) (v : D → ℝ) :
    ∑ d, pair i j p d * v d = Coin.mix p (v i) (v j) := by
  simp [pair,add_mul,ite_mul,sum_add_distrib,Coin.mix]

theorem pair_tv (ne : i ≠ j) (p q : ℝ) : tv (pair i j p) (pair i j q) = |p-q| := by
  have eq (d : D) : |pair i j p d - pair i j q d| =
      (if d = i then |p-q| else 0) + (if d = j then |p-q| else 0) := by
    by_cases hi : d = i
    · subst d; simp [pair,ne]
    by_cases hj : d = j
    · subst d; simp [pair,hi,show 1-p-(1-q) = -(p-q) by ring]; exact abs_sub_comm _ _
    simp [pair,hi,hj]
  simp [tv,eq,sum_add_distrib]

private def restrict : {k : ℕ} → Test A D k → Test A Bool k
  | _, .stop b => .stop b
  | _, .ask a f => .ask a (fun b => restrict (f (if b then i else j)))

private theorem restrict_law (p : A → ℝ) (t : Test A D k) :
    Bandit.win p (restrict i j t) = win (pair i j ∘ p) t ∧
    Bandit.time p (restrict i j t) = time (pair i j ∘ p) t := by
  induction t with
  | stop b => simp [restrict,win,time,Bandit.win,Bandit.time]
  | ask a f ih =>
    simp only [restrict,Bandit.win,Bandit.time,Bool.false_eq_true,if_false,if_true,win,time,
      Function.comp_apply,pair_sum,(ih i).1,(ih j).1,(ih i).2,(ih j).2,and_self]

def binary (e : Audit A D) : Bandit.Audit A where
  depth := e.depth
  tree n := (e.tree n).bind fun t => (restrict i j t).pure
  accept p := e.accept (pair i j ∘ p)
  expected p := e.expected (pair i j ∘ p)

private theorem binary_converges {e : Audit A D} {p : A → ℝ} (h : e.Converges (pair i j ∘ p)) :
    (binary i j e).Converges p := by
  constructor
  · exact h.1.congr' (Filter.Eventually.of_forall fun n => by
      change (e.tree n).avg _ = (e.tree n).avg (fun t => Bandit.win p (restrict i j t))
      congr 1; funext t; exact (restrict_law i j p t).1.symm)
  · exact h.2.congr' (Filter.Eventually.of_forall fun n => by
      change (e.tree n).avg _ = (e.tree n).avg (fun t => Bandit.time p (restrict i j t))
      congr 1; funext t; exact (restrict_law i j p t).2.symm)

variable [Fintype G] {ε δ B : ℝ} {e : Audit (X × Option G) D}

omit [Fintype D] in
theorem pair_affine (p u : G → ℝ) (hp : p ∈ stdSimplex ℝ G) (d : D) :
    ∑ g, p g * pair i j (u g) d = pair i j (∑ g, p g * u g) d := by
  by_cases hi : d = i <;> by_cases hj : d = j <;>
    simp [pair,hi,hj,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,hp.2]

theorem binary_solves (ne : i ≠ j) (h : Solves e ε δ B) :
    TransportGame.Solves (binary i j e) ε δ B := by
  have eq (K : G → X → ℝ) (y : X → ℝ) :
      law (fun g x => pair i j (K g x)) (fun x => pair i j (y x)) = pair i j ∘ TransportGame.law K y := by
    funext a; rcases a with ⟨x,_|g⟩ <;> rfl
  have valid (K : G → X → ℝ) (y : X → ℝ) (hv : TransportGame.Valid K y) :
      Valid (fun g x => pair i j (K g x)) (fun x => pair i j (y x)) := by
    unfold Valid; rw [eq]; exact fun a => pair_law i j (hv a)
  constructor
  · intro K y hv hf
    obtain ⟨p,hp,hw⟩ := hf
    have d := h.yes _ _ (valid K y hv) ⟨p,hp,fun x a => by
      rw [pair_affine i j p (fun g => K g x) hp a,hw]⟩
    rw [eq] at d; exact ⟨binary_converges i j d.1,d.2⟩
  · intro K y hv hf
    have d := h.no _ _ (valid K y hv) (by
      intro p hp; obtain ⟨x,hx⟩ := hf p hp; refine ⟨x,?_⟩
      simp only [pair_affine i j p (fun g => K g x) hp,pair_tv i j ne]; exact hx)
    rw [eq] at d; exact ⟨binary_converges i j d.1,d.2⟩

variable [Fintype X] [Nonempty X] [Nonempty G] [Nontrivial D]

theorem sample_lower (h : Solves e ε δ B) (he : 0 < ε) (hu : ε ≤ 1/4)
    (hd : 0 < δ) (hv : δ ≤ 1/4) :
    ((Fintype.card X : ℝ)+Fintype.card G)*log (1/δ)/(16*ε^2) ≤ B := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne D
  exact TransportGame.sample_lower (binary_solves a b ne h) he hu hd hv

#print axioms binary_solves
#print axioms sample_lower
end
end TransportGame.Categorical
