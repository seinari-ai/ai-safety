import Approx.ChainMass

/-!
# Last-rank rigidity by the chain norm

Zero one nested miss statistic per level. Then every chain has small
absolute weight. The sum of the central binomial coefficients of the
outcome sizes is the normalization of the law that balances all rows.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain Rewards

variable {X : Type*} [DecidableEq X] {D : ℝ}

theorem walk_range (f : Finset X → ℝ) (s : Finset X) (l : List X) :
    walk f s l = ∑ k ∈ range l.length, f (atRank s l (k+1)) := by
  induction l generalizing s with
  | nil => simp [walk]
  | cons i l ih =>
    simp only [walk,ih,List.length_cons,sum_range_succ',atRank,List.take_succ_cons,
      List.toFinset_cons,insert_union,union_insert,List.take_zero,List.toFinset_nil,union_empty]
    exact add_comm _ _

variable [Fintype X] {v : Vector (Finset X)}

theorem dev (hv : taps X (Fintype.card X) v = 0)
    (h : ∀ a b, |MRR X a v - MRR X b v| ≤ D) (a : Order X) :
    walk (fun s => |no_hit reciprocal s v|) ∅ a.val ≤ 2*D*Fintype.card X := by
  let f (s : Finset X) := no_hit reciprocal s v
  have hw (b : Order X) : MRR X b v = walk f ∅ b.val := by simp [MRR,gain,eval,f]
  have he := compare (f := f) (D := D) (fun a b => by rw [← hw,← hw]; exact h a b) a (ref X)
  rw [walk_range]
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) he
  have hlen : a.val.length = Fintype.card X := by rw [(valid.mp a.property).length_eq,length_toList,card_univ]
  have hh : emptyMass (anchor X (k+1)) v = 0 := congrFun hv ⟨k+1,by rw [mem_range,hlen] at hk; omega⟩
  have hz : f (atRank ∅ (ref X).val (k+1)) = 0 := by
    unfold f; rw [atRank,empty_union,no_hit_apply]
    rw [emptyMass_apply,anchor] at hh
    exact mul_eq_zero_of_right _ hh
  rw [hz,sub_zero]

theorem row_bound (hv : taps X (Fintype.card X) v = 0)
    (h : ∀ a b, |MRR X a v - MRR X b v| ≤ D) (s : Finset X) :
    |v s| ≤ peak #s * (2*factor (Fintype.card X)*D) := by
  let n := Fintype.card X
  have hz := taps_zero hv
  have hz' : zeta v ∅ᶜ = 0 := by simp [zeta,hz]
  have hc := cube (w := fun t => |no_hit reciprocal t v|) (fun _ => abs_nonneg _)
    (by rw [no_hit_apply,hz',neg_zero,mul_zero,abs_zero]) (dev hv h) s
  have he := congrArg abs (invert v s)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at he
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ ((mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (n:ℝ)*(n+1) by positivity)).trans_eq
    (by unfold n factor; ring))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,no_hit_apply,compl_compl]
  by_cases ht : #tᶜ = 0
  · have hu : t = ∅ᶜ := by rw [← card_eq_zero.mp ht,compl_compl]
    rw [hu,hz']; simp
  have hs := inverse_drop (s := #tᶜ) (a := -zeta v t) (b := 0) (Nat.pos_of_ne_zero ht)
    (D := |drop reciprocal #tᶜ| * |zeta v t|) (by simp [abs_mul])
  simp only [sub_zero,abs_neg] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hu : (#tᶜ:ℝ) ≤ n := by exact_mod_cast card_le_univ _
  gcongr

def totalPeak (X : Type*) [Fintype X] := ∑ s : Finset X, peak #s

omit [DecidableEq X] in
theorem total_pos (X : Type*) [Fintype X] : 0 < totalPeak X :=
  sum_pos (fun _ _ => positive _) univ_nonempty

def center (X : Type*) [Fintype X] : Simplex (Finset X) :=
  ⟨fun s => peak #s / totalPeak X,fun _ => (div_pos (positive _) (total_pos _)).le,by
    rw [← sum_div]; exact div_self (total_pos X).ne'⟩

omit [DecidableEq X] in
theorem radius (h : v ≠ 0) : ∃ M : ℝ, 0 < M ∧ (∀ s, |v s| ≤ M*peak #s) ∧ (∃ s, |v s| = M*peak #s) := by
  let f (s : Finset X) := |v s| / peak #s
  obtain ⟨t,_,ht⟩ := univ.exists_max_image f univ_nonempty
  have he (s) : |v s| ≤ f t * peak #s := (div_le_iff₀ (positive _)).mp (ht s (mem_univ _))
  refine ⟨f t,?_,he,t,(div_mul_cancel₀ _ (positive _).ne').symm⟩
  by_contra! hn
  exact h (funext fun s => abs_nonpos_iff.mp ((he s).trans
    (mul_nonpos_of_nonpos_of_nonneg hn (positive _).le)))

/-- Full dimension below the chain threshold. -/
theorem rigid (X : Type*) [DecidableEq X] [Fintype X] {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 4 * factor (Fintype.card X) * totalPeak X * ε < 1) :
    dim (MRR X) hε = 2^Fintype.card X - (Fintype.card X + 1) := by
  let n := Fintype.card X
  have hp (y) : 0 < (center X).val y := div_pos (positive _) (total_pos _)
  have htie : tied (MRR X) (center X).val := (hit_tie reciprocal_dec _).mpr
    (fun s t he => by simp only [center,he])
  obtain ⟨H,_,h⟩ := width_at (via (spec (MRR X) hε)) (center X) hp htie
  let G := H.prod (taps X n)
  have hinj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    obtain ⟨M,hM,he,s,hs⟩ := radius hn
    have hH : H v = 0 := congrArg Prod.fst hv
    have hF : taps X n v = 0 := congrArg Prod.snd hv
    let u := M*totalPeak X
    have hu : 0 < u := mul_pos hM (total_pos _)
    have hb (t) : |v t| ≤ u * (center X).val t := by
      simp only [u,center,mul_assoc,mul_div_cancel₀ _ (total_pos X).ne']; exact he t
    have hh := h v hH (taps_zero hF) u u hu hu (fun t => (abs_le.mp (hb t)).1)
      (fun t => (abs_le.mp (hb t)).2)
    have hg := row_bound hF hh s
    rw [hs,mul_comm M] at hg
    have hf := le_of_mul_le_mul_left hg (positive _)
    unfold u at hf
    linarith only [hf,mul_lt_mul_of_pos_right ht hM]
  have hw := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_finset,finrank_prod,Subspace.dual_finrank_eq,dim_coord,dim_coord] at hw
  exact le_antisymm ((minimal hε (upper (ref X) hε)).trans_eq (first_rank reciprocal_dec _))
    (Nat.sub_le_iff_le_add.mpr hw)

end ConvexReports.Approx.Path
