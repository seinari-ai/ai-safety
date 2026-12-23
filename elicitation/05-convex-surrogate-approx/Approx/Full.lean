import Approx.Lower

/-!
# Persistence of the last dimension

The dual of summing subsets is most stable here at a nonuniform tied law.
The center proportional to 2^|y| compensates exactly for the size of each
inverse row. The resulting exponential scale is 3⁻ⁿ, rather than 4⁻ⁿ.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards

variable {X : Type*} [DecidableEq X] {s : Finset X}

omit [DecidableEq X] in
theorem volume (s : Finset X) : ∑ t ∈ s.powerset, (2:ℝ)^#t = 3^#s := by
  simpa only [prod_const,show (1:ℝ)+2 = 3 by norm_num] using
    (prod_one_add (f := fun _ => (2:ℝ)) s).symm

theorem zeta_insert (v : Vector (Finset X)) {i : X} (hi : i ∉ s) :
    zeta (fun t => v (insert i t)) s = zeta v (insert i s) - zeta v s := by
  simp only [zeta,sum_powerset_insert hi,add_sub_cancel_left]

/-- Möbius inversion with a fixed parity sign on the left. -/
theorem invert (v : Vector (Finset X)) (s : Finset X) :
    (-1:ℝ)^#s * v s = ∑ t ∈ s.powerset, (-1:ℝ)^#t * zeta v t := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp [zeta]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_mul,ih (fun t => v (insert i t)),
      sum_powerset_insert hi,← sum_neg_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have hn : i ∉ t := fun e => hi (mem_powerset.mp ht e)
    rw [zeta_insert v hn,card_insert_of_notMem hn,pow_succ]; ring

theorem invert_bound {v : Vector (Finset X)} {D : ℝ} (h : ∀ t, |zeta v t| ≤ D) (s : Finset X) :
    |v s| ≤ 2^#s * D := by
  have he := congrArg abs (invert v s)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at he
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sum_const,card_powerset,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] using sum_le_sum (s := s.powerset)
      (fun t _ => (show |(-1:ℝ)^#t * zeta v t| ≤ D by simpa using h t))

variable [Fintype X]

def central (X : Type*) [DecidableEq X] [Fintype X] : Simplex (Finset X) :=
  ⟨fun s => 2^#s / 3^Fintype.card X,fun _ => by positivity,by
    rw [← sum_div,← powerset_univ,volume,card_univ,div_self (by positivity)]⟩

omit [DecidableEq X] in
theorem radius_eq (v : Vector (Finset X)) (h : v ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ (∀ s, |v s| ≤ M*2^#s) ∧ (∃ s, |v s| = M*2^#s) := by
  let f (s : Finset X) := |v s| / (2:ℝ)^#s
  obtain ⟨t,_,ht⟩ := univ.exists_max_image f univ_nonempty
  have he (s) : |v s| ≤ f t * 2^#s := (div_le_iff₀ (by positivity)).mp (ht s (mem_univ _))
  refine ⟨f t,?_,he,t,(div_mul_cancel₀ _ (by positivity : (2:ℝ)^#t ≠ 0)).symm⟩
  by_contra! hn
  exact h (funext fun s => abs_nonpos_iff.mp ((he s).trans
    (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))))

/-- Exclude a dimension drop by testing all layers at once. -/
theorem persists_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 2 * factor (Fintype.card X) * 3^Fintype.card X * ε < 1)
    (hc : Via (laws (Finset X)) (fun i => near (MRR X) ε i.val) E) :
    2^Fintype.card X - (Fintype.card X+1) ≤ finrank ℝ E := by
  let n := Fintype.card X
  have hp (y) : 0 < (central X).val y := by simp only [central]; positivity
  have htie : tied (MRR X) (central X).val := (hit_tie reciprocal_dec _).mpr
    (fun s t he => by simp only [central,he])
  obtain ⟨H,_,h⟩ := width_at hc (central X) hp htie
  let G := H.prod (taps X n)
  have hinj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    obtain ⟨M,hM,he,s,hs⟩ := radius_eq v hn
    have hH : H v = 0 := congrArg Prod.fst hv
    have hF : taps X n v = 0 := congrArg Prod.snd hv
    let u := M*3^n
    have hu : 0 < u := by unfold u; positivity
    have hb (t) : |v t| ≤ u * (central X).val t := by
      simp only [u,central,n,mul_assoc,mul_div_cancel₀ _ (by positivity : (3:ℝ)^Fintype.card X ≠ 0)]
      convert he t using 1
    have hh := h v hH (taps_zero hF) u u hu hu (fun t => (abs_le.mp (hb t)).1)
      (fun t => (abs_le.mp (hb t)).2)
    have hz (t) : |zeta v t| ≤ factor n * ((u+u)*ε) := by
      simpa only [emptyMass_apply,compl_compl,abs_neg] using
        taps_bound (by positivity) hF hh tᶜ (card_le_univ _)
    have hg := invert_bound hz s
    rw [hs,mul_comm M] at hg
    have hf := le_of_mul_le_mul_left hg (show (0:ℝ) < 2^#s by positivity)
    unfold u n at hf
    linarith only [hf,mul_lt_mul_of_pos_right ht hM]
  have hw := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_finset,finrank_prod,Subspace.dual_finrank_eq,finrank_pi,
    Fintype.card_fin] at hw
  exact Nat.sub_le_iff_le_add.mpr hw

theorem persists (X : Type*) [DecidableEq X] [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 2 * factor (Fintype.card X) * 3^Fintype.card X * ε < 1) :
    dim (MRR X) hε = 2^Fintype.card X - (Fintype.card X + 1) := by
  refine le_antisymm ?_ (by simpa only [dim_coord] using persists_lower hε ht (via (spec (MRR X) hε)))
  exact (minimal hε (upper (ref X) hε)).trans_eq (first_rank reciprocal_dec _)

end ConvexReports.Approx
