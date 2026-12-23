import Approx.PairFace

/-! # A quadratic plateau for mean average precision -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards

namespace APFace
variable {X : Type*} [DecidableEq X] [Fintype X] [Nonempty X] {D : ℝ}

def pin (s : Finset X) : Vector (Rows X) →ₗ[ℝ] ℝ :=
  (LinearMap.proj s).comp ((contain per_hit).comp (inject (embed X)))

theorem inverse (i : X) (s : Finset X) (hs : #s = 2) (v : Vector (Rows X))
    (hi : pin {i} v = 0) (hp : pin s v = 0) (hD : 0 ≤ D)
    (h : ∀ a b : Order X, |mapScore X a (inject (embed X) v) - mapScore X b (inject (embed X) v)| ≤ D)
    (t : Rows X) : |v t| ≤ 32 * D * budget t := by
  change obs v {i} = 0 at hi
  change obs v s = 0 at hp
  have hs' (w : Rows X) (hw : #w.val = 2) : |obs v w.val| ≤ 16 * D := by
    have hl := pairs hD h hw hs
    change |obs v w.val - obs v s| ≤ _ at hl
    rwa [hp,sub_zero] at hl
  rcases size t with ht|ht
  · obtain ⟨j,hj⟩ := card_eq_one.mp ht
    have hm := singles h j i
    change |obs v {j} - obs v {i}| ≤ _ at hm
    rw [hi,sub_zero,singleton] at hm
    let U := univ.filter fun w : Rows X => j ∈ w.val ∧ #w.val = 2
    have hh : |∑ w ∈ U, obs v w.val| ≤ Fintype.card X * (16 * D) := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul U _ _ (fun t ht =>
        hs' t (mem_filter.mp ht).2.2)).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (incident j)) (by positivity)
    rw [budget,if_pos ht,show t = one j from Subtype.ext hj]
    have hn : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hm' := abs_le.mp hm
    have hh' := abs_le.mp hh
    unfold U at hh'
    exact abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_left hn hD])
  rw [budget,if_neg (by omega : #t.val ≠ 1),mul_one]
  have hw := hs' t ht
  rw [pair v ht,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hw
  linarith

end APFace

open APFace

theorem map_persists (X : Type*) [DecidableEq X] [Fintype X] (hn : 2 ≤ Fintype.card X)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 64 * ((Fintype.card X:ℝ)^2 + (Fintype.card X).choose 2) * ε < 1) :
    dim (mapScore X) hε = Fintype.card X + (Fintype.card X).choose 2 - 2 := by
  have hJ : ∀ j ∈ ({1,2} : Finset ℕ), j ≤ Fintype.card X := by simp; omega
  have hr : rank (mapScore X) (ref X) = Fintype.card X + (Fintype.card X).choose 2 - 2 := by
    simpa only [count,sum_pair (by decide : 1 ≠ (2:ℕ)),card_pair (by decide : 1 ≠ (2:ℕ)),
      Nat.choose_one_right,mapScore,binary] using exact_size (X := X) reciprocal_dec per_hit_ne hJ
  refine le_antisymm ((minimal hε (upper _ hε)).trans_eq hr) ?_
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let i := Classical.arbitrary X
  let _ : Nonempty (Rows X) := ⟨one i⟩
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show 2 ≤ #(univ : Finset X) by simpa)
  obtain ⟨H,h⟩ := section_width (embed X) (via (spec (mapScore X) hε)) budget APFace.pos center
  have hinj : Function.Injective (H.prod ((pin {i}).prod (pin s))) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn'
    obtain ⟨r,hr,he,t,hmax⟩ := weighted_radius budget v APFace.pos hn'
    have hw := h v (congrArg Prod.fst hv) r hr he
    rw [cost] at hw
    have h₁ : pin {i} v = 0 := congrArg (Prod.fst ∘ Prod.snd) hv
    have h₂ : pin s v = 0 := congrArg (Prod.snd ∘ Prod.snd) hv
    have hh := APFace.inverse i s hs v h₁ h₂ (by positivity) hw t
    rw [hmax] at hh
    have ha := le_of_mul_le_mul_right hh (APFace.pos t)
    linarith only [ha,mul_lt_mul_of_pos_left ht hr]
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,active_card,sum_pair (by decide : 1 ≠ (2:ℕ)),Nat.choose_one_right,finrank_prod,
    finrank_prod,Subspace.dual_finrank_eq,dim_coord,finrank_self] at hh
  exact Nat.sub_le_iff_le_add.mpr hh

end ConvexReports.Approx
