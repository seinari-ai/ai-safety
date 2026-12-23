import Pure.TransportCategoricalAudit

/-! Transfer one-row indistinguishability to an expected sample lower bound.
Refuse query h+1 in the distinguished row. A single original null run pays
for all row truncations, including the case h=0. -/
namespace TransportGame.Categorical
open Finset Controlled Filter
open scoped Classical Topology
noncomputable section
variable {X G D I : Type} [Fintype D] [Fintype X] [Fintype I] {k : ℕ}
variable (p : (X × Option G → D → ℝ)) (x : X)

def count : {k : ℕ} → Test (X × Option G) D k → ℝ
  | _, .stop _ => 0
  | _, .ask a f => (if a.1 = x then 1 else 0) + ∑ d, p a d * count (f d)

def clipped : {k : ℕ} → Test (X × Option G) D k → ℕ → ℝ
  | _, .stop b, _ => if b then 1 else 0
  | _, .ask a f, h => if a.1 = x ∧ h = 0 then 0 else
      ∑ d, p a d * clipped (f d) (if a.1 = x then h-1 else h)

omit [Fintype I] in
theorem count_sum (t : Test (X × Option G) D k) : ∑ x, count p x t = time p t := by
  induction t with
  | stop => simp [time,count]
  | ask a f ih =>
    simp only [time,count,sum_add_distrib]; rw [sum_comm (s := univ (α := X)) (t := univ (α := D))]
    simp [← mul_sum,ih]

omit [Fintype I] [Fintype X] in
theorem clip_bound (v : ∀ a, p a ∈ stdSimplex ℝ D) (t : Test (X × Option G) D k) (h : ℕ) :
    0 ≤ win p t - clipped p x t h ∧ ((h:ℝ)+1)*(win p t - clipped p x t h) ≤ count p x t ∧
    win p t ≤ 1 ∧ 0 ≤ count p x t := by
  induction t generalizing h with
  | stop b => cases b <;> simp [win,clipped,count]
  | ask a f ih =>
    let j := if a.1 = x then h-1 else h
    have u := v a
    have z : ∑ d, p a d * win p (f d) ≤ 1 := by
      simpa [u.2] using sum_le_sum (s := univ) (fun d _ => mul_le_mul_of_nonneg_left (ih d j).2.2.1 (u.1 d))
    have c : 0 ≤ ∑ d, p a d * count p x (f d) := sum_nonneg fun d _ => mul_nonneg (u.1 d) (ih d j).2.2.2
    have pos (n : ℕ) (t : Test (X × Option G) D n) : 0 ≤ win p t := by
      induction t with
      | stop b => cases b <;> simp [win]
      | ask i _ step => rw [win]; exact sum_nonneg fun d _ => mul_nonneg ((v i).1 d) (step d)
    have r := pos _ (.ask a f)
    rw [win] at r
    rw [win,count,clipped]
    refine ⟨?_,?_,z,add_nonneg (by split <;> norm_num) c⟩
    · split
      · simpa using r
      rw [← sum_sub_distrib]; exact sum_nonneg fun d _ => by
        rw [← mul_sub]; exact mul_nonneg (u.1 d) (ih d j).1
    split
    · rename_i h0; rw [if_pos h0.1,h0.2]; push_cast; linarith
    · rename_i go
      let L := (∑ d, p a d * win p (f d)) - ∑ d, p a d * clipped p x (f d) j
      have lo : (j+1:ℝ)*L ≤ ∑ d, p a d * count p x (f d) := by
        unfold L; rw [← sum_sub_distrib,mul_sum]; refine sum_le_sum fun d _ => ?_
        rw [← mul_sub,mul_left_comm]; exact mul_le_mul_of_nonneg_left (ih d j).2.1 (u.1 d)
      change (h+1:ℝ)*L ≤ _
      by_cases eq : a.1 = x
      · rw [if_pos eq]; have hj : (h:ℝ) = j + 1 := by
          exact_mod_cast (show h = j+1 by unfold j; rw [if_pos eq]; have : h ≠ 0 := fun e => go ⟨eq,e⟩; omega)
        have m (n : ℕ) (t : Test (X × Option G) D n) (l : ℕ) : 0 ≤ clipped p x t l := by
          induction t generalizing l with
          | stop b => cases b <;> simp [clipped]
          | ask i _ step => rw [clipped]; split; exact le_rfl; exact sum_nonneg fun d _ => mul_nonneg ((v i).1 d) (step d _)
        have b : L ≤ 1 := (sub_le_self _ (sum_nonneg fun d _ => mul_nonneg (u.1 d) (m _ (f d) j))).trans z
        rw [hj]; linarith
      · rw [if_neg eq,zero_add]; have hj : j = h := if_neg eq; rwa [hj] at lo

/-- The sole one-row hardness input: after at most h calls at row x, the
mixtures differ in acceptance by at most τ. Both can use arbitrary other
rows, with their shared nuisance distribution. -/
def Hard (w : I → ℝ) (P : I → (X × Option G → D → ℝ)) (Q : X → I → (X × Option G → D → ℝ)) (h : ℕ) (τ M : ℝ) : Prop :=
  0 ≤ M ∧
  ∀ x k (t : Test (X × Option G) D k), ∑ i, w i * (clipped (P i) x t h - M * clipped (Q x i) x t h) ≤ τ

variable {w : I → ℝ} {P : I → (X × Option G → D → ℝ)} {Q : X → I → (X × Option G → D → ℝ)} {h : ℕ} {τ M : ℝ}

private theorem finite_cost (hw : w ∈ stdSimplex ℝ I) (hard : Hard w P Q h τ M)
    (v : ∀ i a, P i a ∈ stdSimplex ℝ D) (u : ∀ x i a, Q x i a ∈ stdSimplex ℝ D)
    (e : Experiment (X × Option G) D k) :
    ((h:ℝ)+1) * ∑ x, ((∑ i, w i * (report e (P i) - M * report e (Q x i))) - τ) ≤
      ∑ i, w i * calls e (P i) := by
  let R (x : X) := (∑ i, w i • (win (P i) (k := k) - M • win (Q x i))) - τ • (1 : Test (X × Option G) D k → ℝ)
  have a := e.pos ((∑ i, w i • (time (P i) (k := k))) - ((h:ℝ)+1) • ∑ x, R x) fun t => by
    simp only [R,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,Finset.sum_apply,mul_one,sub_nonneg]
    simp_rw [← count_sum]; simp only [mul_sum]; rw [sum_comm (s := univ (α := I)) (t := univ (α := X))]
    refine sum_le_sum fun x _ => ?_
    have b := mul_le_mul_of_nonneg_left (hard.2 x k t) (show 0 ≤ (h:ℝ)+1 by positivity)
    rw [mul_sum] at b
    rw [mul_sub,mul_sum,sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add_right b _)
    rw [← sum_add_distrib]; refine sum_le_sum fun i _ => ?_
    have s := (clip_bound (P i) x (v i) t h).2.1
    have z := mul_nonneg (show 0 ≤ (h:ℝ)+1 by positivity) (mul_nonneg hard.1 (clip_bound (Q x i) x (u x i) t h).1)
    rw [mul_left_comm,mul_left_comm ((h:ℝ)+1),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw.1 i); linarith
  simpa only [R,map_sub,map_sum,map_smul,e.total,smul_eq_mul,mul_one,sub_nonneg,report,calls] using a

/-- A finite prior on each promise and one-sided indistinguishability up to
h local requests imply m(h+1)(1−δ−Mδ−τ) expected calls. -/
theorem truncation_lower [Fintype G] {e : Audit (X × Option G) D} {ε δ B : ℝ}
    (solves : Solves e ε δ B) (hw : w ∈ stdSimplex ℝ I) (hard : Hard w P Q h τ M)
    (null : ∀ i, ∃ K y, P i = law K y ∧ Valid K y ∧ Fits K y)
    (alt : ∀ x i, ∃ K y, Q x i = law K y ∧ Valid K y ∧ Far K y ε) :
    ((h:ℝ)+1) * Fintype.card X * (1-δ-M*δ-τ) ≤ B := by
  have yes (i) : (∀ a, P i a ∈ stdSimplex ℝ D) ∧ e.Converges (P i) ∧
      e.expected (P i) ≤ B ∧ 1-δ ≤ e.accept (P i) := by
    obtain ⟨K,y,eq,v,t⟩ := null i; rw [eq]; exact ⟨v,solves.yes K y v t⟩
  have no (x i) : (∀ a, Q x i a ∈ stdSimplex ℝ D) ∧ e.Converges (Q x i) ∧
      e.expected (Q x i) ≤ B ∧ e.accept (Q x i) ≤ δ := by
    obtain ⟨K,y,eq,v,t⟩ := alt x i; rw [eq]; exact ⟨v,solves.no K y v t⟩
  have main : ((h:ℝ)+1) * ∑ x, ((∑ i, w i * (e.accept (P i) - M * e.accept (Q x i))) - τ) ≤
      ∑ i, w i * e.expected (P i) := by
    exact le_of_tendsto_of_tendsto ((tendsto_finsetSum univ fun x _ =>
      (tendsto_finsetSum univ fun i _ => (((yes i).2.1.1.sub ((no x i).2.1.1.const_mul M)).const_mul (w i))).sub_const τ).const_mul _)
      (tendsto_finsetSum univ fun i _ => (yes i).2.1.2.const_mul (w i))
      (Eventually.of_forall fun j => finite_cost hw hard (fun i => (yes i).1) (fun x i => (no x i).1) (e.tree j))
  refine le_trans ?_ (main.trans ?_)
  · rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (Fintype.card X : ℝ) * (1-δ-M*δ-τ) = ∑ _x : X, (1-δ-M*δ-τ) by simp [mul_sub]]
    refine sum_le_sum fun x _ => sub_le_sub_right ?_ τ
    have gap (i) : 1-δ-M*δ ≤ e.accept (P i) - M * e.accept (Q x i) := sub_le_sub (yes i).2.2.2 (mul_le_mul_of_nonneg_left (no x i).2.2.2 hard.1)
    exact le_trans (by rw [← sum_mul,hw.2,one_mul]) (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (gap i) (hw.1 i))
  · exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (yes i).2.2.1 (hw.1 i)).trans_eq
      (by rw [← sum_mul,hw.2,one_mul])

#print axioms truncation_lower
end
end TransportGame.Categorical
