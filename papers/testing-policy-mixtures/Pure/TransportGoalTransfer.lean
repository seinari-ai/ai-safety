import Pure.TransportUnequal

/-! One common live tape and a hidden pivot tape. Accept on both caps. The
rejection event can only shrink, so the frequent far side pays for both
cutoffs, including after an affine change of measure. -/
namespace TransportGame.Pool.Unequal
open Finset Controlled Categorical Filter
open scoped Classical Topology
noncomputable section
variable {X G D I : Type} [Fintype D] {k T h : ℕ}
local notation "Action" => X × Option G

private def hits (p : Action → D → ℝ) (g : G) : {k : ℕ} → Test Action D k → ℝ
  | _, .stop _ => 0
  | _, .ask a f => (if a.2 = some g then 1 else 0) + ∑ d, p a d * hits p g (f d)

private def cut (z : ℝ) (p : Action → D → ℝ) (g : G) : {k : ℕ} → Test Action D k → ℕ → ℕ → ℝ
  | _, .stop b, _, _ => if b then 1 else 0
  | _, .ask _ _, 0, _ => z
  | _, .ask a f, T+1, h => if a.2 = some g ∧ h = 0 then 1 else
      ∑ d, p a d * cut z p g (f d) T (if a.2 = some g then h-1 else h)

private theorem charge [Fintype G] (p : Action → D → ℝ) (t : Test Action D k) :
    (∀ a d, 0 ≤ p a d) → ∑ g, hits p g t ≤ time p t := by
  intro v
  induction t with
  | stop => simp [hits,time]
  | ask a f ih =>
    simp only [time,hits,sum_add_distrib]
    rw [sum_comm (s := univ (α := G)) (t := univ (α := D))]
    apply add_le_add
    · cases a with | mk x j => cases j <;> simp
    · refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ih d) (v a d)

private theorem bounds (p : Action → D → ℝ) (v : ∀ a, p a ∈ stdSimplex ℝ D) (g : G)
    (t : Test Action D k) (T h : ℕ) :
    (T+1:ℝ)*(cut 1 p g t T h - cut 0 p g t T h) ≤ time p t ∧
    (h+1:ℝ)*(cut 0 p g t T h - win p t) ≤ hits p g t ∧
    win p t ∈ Set.Icc (0:ℝ) 1 ∧ cut 0 p g t T h ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ time p t ∧ 0 ≤ hits p g t ∧ win p t ≤ cut 1 p g t T h ∧ cut 1 p g t T h ≤ 1 := by
  induction t generalizing T h with
  | stop b => cases b <;> simp [win,time,cut,hits]
  | ask a f ih =>
    let j := if a.2 = some g then h-1 else h
    let r := T-1
    have u := v a
    have prob (F : D → ℝ) (b : ∀ d, F d ∈ Set.Icc (0:ℝ) 1) :
        (∑ d, p a d * F d) ∈ Set.Icc (0:ℝ) 1 := by
      exact ⟨sum_nonneg fun d _ => mul_nonneg (u.1 d) (b d).1,
        by simpa [u.2] using sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (b d).2 (u.1 d)⟩
    have w := prob _ (fun d => (ih d r j).2.2.1)
    have w1 := sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (ih d r j).2.2.2.2.2.2.1 (u.1 d)
    have u1 : ∑ d, p a d * cut 1 p g (f d) r j ≤ 1 := by
      simpa [u.2] using sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (ih d r j).2.2.2.2.2.2.2 (u.1 d)
    have c := prob _ (fun d => (ih d r j).2.2.2.1)
    have pt := sum_nonneg (s := univ) fun d _ => mul_nonneg (u.1 d) (ih d r j).2.2.2.2.1
    have ph := sum_nonneg (s := univ) fun d _ => mul_nonneg (u.1 d) (ih d r j).2.2.2.2.2.1
    have pay := (show 0 ≤ if a.2 = some g then (1:ℝ) else 0 by split <;> norm_num)
    rw [win,time,hits]
    have nw := w.1; have uw := w.2; have nc := c.1; have uc := c.2
    cases T with
    | zero =>
      rw [cut,cut,Nat.cast_zero,zero_add,one_mul,sub_zero]
      exact ⟨by linarith, (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
        (add_nonneg pay ph),w,by simp,by positivity,add_nonneg pay ph,uw,le_rfl⟩
    | succ T =>
      rw [cut,cut]; split
      · rename_i stop; rw [if_pos stop.1,stop.2,Nat.cast_zero,zero_add,one_mul]
        exact ⟨(mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity),
          by linarith,w,by simp,by positivity,by positivity,uw,le_rfl⟩
      · rename_i cont
        have first := sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (ih d r j).1 (u.1 d)
        have snd := sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (ih d r j).2.1 (u.1 d)
        simp only [mul_left_comm (p a _) ((r:ℝ)+1),← mul_sum,mul_sub,sum_sub_distrib] at first
        simp only [mul_left_comm (p a _) ((j:ℝ)+1),← mul_sum,mul_sub,sum_sub_distrib] at snd
        refine ⟨?_,?_,w,c,by positivity,add_nonneg pay ph,w1,u1⟩
        · rw [Nat.cast_succ]; change (↑T+1+1)*((∑ d, p a d * cut 1 p g (f d) r j) - ∑ d, p a d * cut 0 p g (f d) r j) ≤ _
          have eq : (r:ℝ) = T := by simp [r]
          linarith only [first,nc,u1,congrArg (fun z : ℝ => z * (∑ d, p a d * cut 1 p g (f d) r j)) eq,
            congrArg (fun z : ℝ => z * (∑ d, p a d * cut 0 p g (f d) r j)) eq]
        · change (h+1:ℝ)*((∑ d, p a d * cut 0 p g (f d) r j) - _) ≤ _
          by_cases e : a.2 = some g
          · rw [if_pos e]
            have eq : (h:ℝ) = j+1 := by
              exact_mod_cast (show h = j+1 by unfold j; rw [if_pos e]; have : h ≠ 0 := fun z => cont ⟨e,z⟩; omega)
            rw [eq]; linarith only [snd,uc,nw]
          · rw [if_neg e,zero_add]; have eq : j = h := if_neg e
            rw [← eq]; linarith only [snd]

variable [Fintype I] {w : I → ℝ} {p q : I → D → ℝ} {flip : D → D} {ε δ B : ℝ}
private def world (g : G) (p q r : D → ℝ) : Action → D → ℝ :=
  fun a => if a.2 = some g then r else if a.2.isSome then q else p

private theorem replay (g : G) (t : Test Action D k) (T h : ℕ) (flip : D → D) :
    ∃ f : (Fin T → D) → (Fin h → D) → ℝ, (∀ u v, f u v ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ p q r, p ∈ stdSimplex ℝ D → r ∈ stdSimplex ℝ D →
      (∀ F : D → ℝ, avg q F = avg p (fun x => F (flip x))) →
      cut 1 (world g p q r) g t T h = avg (iid p T) (fun u => avg (iid r h) (f u)) := by
  induction t generalizing T h with
  | stop b =>
    refine ⟨fun _ _ => if b then 1 else 0,fun _ _ => by cases b <;> simp,fun p q r hp hr _ => ?_⟩
    rw [cut]; simp only [iid,avg_const (joint_mem fun _ => hr),avg_const (joint_mem fun _ => hp)]
  | ask a k ih =>
    cases T with
    | zero =>
      refine ⟨fun _ _ => 1,fun _ _ => by simp,fun p q r hp hr _ => ?_⟩
      rw [cut]; simp only [iid,avg_const (joint_mem fun _ => hr),avg_const (joint_mem fun _ => hp)]
    | succ T =>
      by_cases piv : a.2 = some g
      · cases h with
        | zero =>
          refine ⟨fun _ _ => 1,fun _ _ => by simp,fun p q r hp hr _ => ?_⟩
          simp only [cut,piv,and_self,if_true,iid,avg_const (joint_mem fun _ => hr),avg_const (joint_mem fun _ => hp)]
        | succ h =>
          -- The global step consumes time, not a reference symbol. The shortened
          -- recursive reference tape uses the unused tail, independent of the pivot.
          choose R b e using fun d => ih d T h
          refine ⟨fun u v => R (v 0) (fun j => u j.succ) (fun j => v j.succ),fun _ _ => b _ _ _,?_⟩
          intro p q r hp hr conv
          simp only [cut,piv,true_and,Nat.succ_ne_zero,if_false,if_true,Nat.add_sub_cancel,
            fun d => e d p q r hp hr conv,iid_cons,Fin.cons_zero,Fin.cons_succ]
          rw [avg_const hp]
          simp only [world,piv,if_true,avg,mul_sum]
          rw [sum_comm (s := univ (α := D)) (t := univ (α := Fin T → D))]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
      · choose F m z using fun d => ih d T h
        let ϕ := if a.2.isSome then flip else id
        refine ⟨fun u v => F (ϕ (u 0)) (fun j => u j.succ) v,fun _ _ => m _ _ _,?_⟩
        intro p q r hp hr conv
        simp only [cut,piv,false_and,if_false,fun d => z d p q r hp hr conv,iid_cons,Fin.cons_zero,Fin.cons_succ]
        let M (d : D) := avg (iid p T) (fun u => avg (iid r h) (F d u))
        change avg (world g p q r a) M = avg p (fun x => M (ϕ x))
        by_cases h : a.2.isSome = true
        · simpa only [world,piv,if_false,h,if_true,ϕ] using conv M
        · simp [world,piv,h,ϕ]

private def model (p q : D → ℝ) : Action → D → ℝ :=
  Categorical.law (fun _ _ => q) (fun _ => p)

omit [Fintype D] in
private theorem model_eq (g : G) (p q : D → ℝ) :
    world (X := X) g p q q = model p q := by
  funext ⟨x,j⟩; cases j <;> simp [world,model,Categorical.law]

private theorem valid (g : G) {p q : D → ℝ} (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) :
    ∀ a : Action, world g p q p a ∈ stdSimplex ℝ D := by
  intro a; unfold world; split_ifs <;> assumption

private theorem base_valid {p q : D → ℝ} (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) :
    ∀ a : Action, model p q a ∈ stdSimplex ℝ D := by
  rintro ⟨x,_|g⟩; exact hp; exact hq

variable [Fintype G] {M τ : ℝ}
private theorem tree (H : Compared w p q flip T h ε (fun a b => M*a-b ≤ τ)) (hm : 0 ≤ M) (t : Test Action D k) :
    ∑ g : G, (∑ i, w i * ((T+1:ℝ)*(h+1:ℝ)*(M*win (world g (p i) (q i) (p i)) t -
      win (model (p i) (q i)) t) - (h+1:ℝ)*time (model (p i) (q i)) t)) ≤
      (Fintype.card G:ℝ)*((T+1:ℝ)*(h+1:ℝ)*τ) +
      ∑ i, w i * ((T+1:ℝ)*time (model (p i) (q i)) t) := by
  have ht : 0 ≤ (T+1:ℝ) := by positivity
  have hh : 0 ≤ (h+1:ℝ) := by positivity
  let P (g : G) (i : I) := world (X := X) g (p i) (q i) (p i)
  let Q (i : I) := model (X := X) (G := G) (p i) (q i)
  have gap (g : G) : ∑ i, w i*(M*cut 1 (P g i) g t T h-cut 1 (Q i) g t T h) ≤ τ := by
    obtain ⟨F,m,z⟩ := replay g t T h flip
    apply le_trans _ (H.indist F m); apply le_of_eq; rw [avg,avg,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold P Q; rw [mul_left_comm M,← mul_sub,← model_eq g,z _ _ _ (H.live i) (H.live i) (H.convert i),
      z _ _ _ (H.live i) (H.base i) (H.convert i)]
  have piece (g : G) : (∑ i, w i*((T+1:ℝ)*(h+1:ℝ)*(M*win (P g i) t-win (Q i) t) - (h+1:ℝ)*time (Q i) t)) ≤
      (T+1:ℝ)*(h+1:ℝ)*τ + ∑ i, w i*((T+1:ℝ)*hits (Q i) g t) := by
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (gap g) (mul_nonneg ht hh)) _)
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have a := mul_le_mul_of_nonneg_left (bounds (Q i) (base_valid (H.live i) (H.base i)) g t T h).1 hh
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (bounds (P g i) (valid g (H.live i) (H.base i)) g t T h).2.2.2.2.2.2.1 hm) (mul_nonneg ht hh)
    have b := mul_le_mul_of_nonneg_left (bounds (Q i) (base_valid (H.live i) (H.base i)) g t T h).2.1 ht
    rw [mul_left_comm ((T+1:ℝ)*(h+1:ℝ)),← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [a,b,c]) (H.prior.1 i)
  apply (sum_le_sum (s := univ) fun g _ => piece g).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (charge (Q i) t (fun a d => (base_valid (H.live i) (H.base i) a).1 d)) ht) (H.prior.1 i)

private theorem finite (H : Compared w p q flip T h ε (fun a b => M*a-b ≤ τ)) (hm : 0 ≤ M) (E : Experiment Action D k) :
    ∑ g : G, (∑ i, w i * ((T+1:ℝ)*(h+1:ℝ)*(M*report E (world g (p i) (q i) (p i)) -
      report E (model (p i) (q i))) - (h+1:ℝ)*calls E (model (p i) (q i)))) ≤
      (Fintype.card G:ℝ)*((T+1:ℝ)*(h+1:ℝ)*τ) +
      ∑ i, w i * ((T+1:ℝ)*calls E (model (p i) (q i))) := by
  let P (g : G) (i : I) := world (X := X) g (p i) (q i) (p i)
  let Q (i : I) := model (X := X) (G := G) (p i) (q i)
  have comp := E.pos (((Fintype.card G:ℝ)*((T+1:ℝ)*(h+1:ℝ)*τ)) • (1 : Test Action D k → ℝ) +
    (∑ i, w i • ((T+1:ℝ) • time (Q i))) -
    ∑ g, ∑ i, w i • (((T+1:ℝ)*(h+1:ℝ)) • (M • win (P g i) - win (Q i)) - (h+1:ℝ) • time (Q i))) fun t => by
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,Finset.sum_apply,mul_one,sub_nonneg]
      exact tree H hm t
  simpa only [map_sub,map_add,map_sum,map_smul,E.total,smul_eq_mul,mul_one,sub_nonneg,report,calls,P,Q] using comp

/-- A hidden matching goal among identical decoys makes the two-tape
comparison necessary even for randomized, unbounded stopping times. -/
theorem affine [Nonempty X] [Nonempty G] {e : Audit Action D}
    (H : Compared w p q flip T h ε (fun a b => M*a-b ≤ τ)) (hm : 0 ≤ M) (sol : Solves e ε δ B) (hd : τ+1/4 ≤ M*(1-δ)-δ)
    (cap : (T:ℝ) ≤ (Fintype.card G:ℝ)*(h+1)/16) : (T+1:ℝ)/8 ≤ B := by
  let P (g : G) (i : I) := world (X := X) g (p i) (q i) (p i)
  let Q (i : I) := model (X := X) (G := G) (p i) (q i)
  have yes (g : G) (i : I) : e.Converges (P g i) ∧ e.expected (P g i) ≤ B ∧ 1-δ ≤ e.accept (P g i) := by
    let K (j : G) (_ : X) := if j = g then p i else q i
    have eq : P g i = Categorical.law K (fun _ => p i) := by
      funext ⟨x,j⟩; cases j <;> simp [P,world,K,Categorical.law]
    rw [eq]; apply sol.yes
    · unfold Categorical.Valid; rw [← eq]; exact valid g (H.live i) (H.base i)
    · exact ⟨fun j => if j = g then 1 else 0,⟨fun j => by dsimp; split <;> norm_num,by simp⟩,
        fun x d => by simp [ite_mul,K]⟩
  have no (i : I) : e.Converges (Q i) ∧ e.expected (Q i) ≤ B ∧ e.accept (Q i) ≤ δ := by
    apply sol.no (fun _ _ => q i) (fun _ => p i) (base_valid (H.live i) (H.base i))
    intro r hr
    refine ⟨Classical.arbitrary X,?_⟩
    simp only [← sum_mul,hr.2,one_mul]
    simpa only [tv,abs_sub_comm (q i _)] using H.far i
  let U : ℝ := T+1
  let V : ℝ := h+1
  let K : ℝ := Fintype.card G
  have pu : 0 < U := by unfold U; positivity
  have pv : 0 < V := by unfold V; positivity
  have kg : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have pk := zero_lt_one.trans_le kg
  have big : U ≤ K*V := by
    have kt : 0 ≤ K*h := by positivity
    change (T:ℝ) ≤ K*(h+1)/16 at cap
    by_cases z : T = 0
    · unfold V U; rw [z,Nat.cast_zero]; linarith
    · have nz : (1:ℝ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      unfold U V; linarith
  have main : ∑ g : G, (∑ i, w i * (U*V*(M*e.accept (P g i)-e.accept (Q i))-V*e.expected (Q i))) ≤
      K*(U*V*τ) + ∑ i, w i*(U*e.expected (Q i)) := by
    exact le_of_tendsto_of_tendsto (tendsto_finsetSum univ fun g _ => tendsto_finsetSum univ fun i _ =>
      (((((yes g i).1.1.const_mul M).sub (no i).1.1).const_mul (U*V)).sub ((no i).1.2.const_mul V)).const_mul (w i))
      ((tendsto_finsetSum univ fun i _ => ((no i).1.2.const_mul U).const_mul (w i)).const_add (K*(U*V*τ)))
      (Eventually.of_forall fun j => finite H hm (e.tree j))
  have bot : K*(U*V*(τ+1/4)-V*B) ≤ K*(U*V*τ)+U*B := by
    apply le_trans _ (main.trans _)
    · rw [show K*(U*V*(τ+1/4)-V*B) = ∑ _g : G, (U*V*(τ+1/4)-V*B) by simp [K,mul_sub]]
      refine sum_le_sum fun g _ => ?_
      apply le_trans (avg_const H.prior (U*V*(τ+1/4)-V*B)).ge
      refine avg_le H.prior fun i => sub_le_sub (mul_le_mul_of_nonneg_left
        (hd.trans (sub_le_sub (mul_le_mul_of_nonneg_left (yes g i).2.2 hm) (no i).2.2)) (mul_pos pu pv).le)
        (mul_le_mul_of_nonneg_left (no i).2.1 pv.le)
    · exact add_le_add le_rfl ((avg_le H.prior (fun i => mul_le_mul_of_nonneg_left (no i).2.1 pu.le)).trans_eq
        (avg_const H.prior (U*B)))
  change U/8 ≤ B
  by_contra! bad
  linarith only [bot,mul_lt_mul_of_pos_left bad (mul_pos pk pv),mul_lt_mul_of_pos_left bad pu,
    mul_le_mul_of_nonneg_right big pu.le]

theorem lower [Nonempty X] [Nonempty G] {e : Audit Action D}
    (H : Unequal w p q flip T h ε (1/4)) (sol : Solves e ε δ B) (hd : δ ≤ 1/4)
    (cap : (T:ℝ) ≤ (Fintype.card G:ℝ)*(h+1)/16) : (T+1:ℝ)/8 ≤ B := by
  apply affine (M := 1) (τ := 1/4) (w := w) (p := p) (q := q) (flip := flip) _ zero_le_one sol (by linarith) cap
  simpa only [one_mul] using H

#print axioms lower
end
end TransportGame.Pool.Unequal
