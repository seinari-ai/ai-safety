import Approx.Moments

/-! # Discounted cumulative gain on an arbitrary joint law -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X] [Nonempty X] {u d : ℕ → ℝ} {ε : ℝ}

def unitFace (X : Type*) [DecidableEq X] : X ↪ Finset X := ⟨fun i => {i},fun _ _ h => singleton_injective h⟩

omit [Nonempty X] in
theorem unit_moment (v : Vector X) (i : X) :
    contain u (inject (unitFace X) v) {i} = v i * u 1 := by
  rw [on_face]; simp [show ∀ j, unitFace X j = {j} from fun _ => rfl]

omit [Nonempty X] in
theorem one_tie (h : ∀ k, d (k+1) < d k) :
    tied (binary {1} u (drop d)) (inject (unitFace X) (fun _ => 1)) := by
  apply (score_tie (drop_ne h) _).mpr
  rintro ⟨s,hs⟩ ⟨t,ht⟩ _
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_singleton.mp hs)
  obtain ⟨j,rfl⟩ := card_eq_one.mp (mem_singleton.mp ht)
  change contain u _ {i} = contain u _ {j}
  rw [unit_moment,unit_moment]

theorem dcg_persists (hε : 0 ≤ ε) (hd : ∀ k, d (k+1) < d k) (hu : ∀ k, u k ≠ 0)
    (ht : (Fintype.card X:ℝ) * ε < drop d 1 * |u 1|) :
    dim (binary (X := X) {1} u (drop d)) hε = Fintype.card X-1 := by
  let R := binary (X := X) {1} u (drop d)
  have hi := Fintype.card_pos (α := X)
  refine le_antisymm ((minimal hε (upper (ref X) hε)).trans_eq ?_) ?_
  · simpa only [count,sum_singleton,card_singleton,Nat.choose_one_right] using
      exact_size (X := X) hd hu (J := {1}) (by simpa)
  let W (a : Order X) := (R a).comp (inject (unitFace X))
  have hf : Via (laws X) (fun i => near W ε i.val) (Coord (dim R hε)) := by
    have hh := face (G := fun i => near R ε i.val) (unitFace X) (via (spec _ hε))
    simpa only [laws,Targets.obs,Function.comp_def,near,W,LinearMap.comp_apply,inject_law] using hh
  obtain ⟨H,h⟩ := width hf (one_tie hd)
  have hinj : Function.Injective (H.prod (Bands.total X)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have hH : H v = 0 := congrArg Prod.fst hv
    have hz : ∑ x, v x = 0 := (Bands.total_apply v).symm.trans (congrArg Prod.snd hv)
    obtain ⟨i,j,hi,hj,hl,hr⟩ := extrema v hz hn
    have hw := h v hH hz (-v j) (v i) (by linarith) hi (by simpa) hr
    have he := single_span (p := inject (unitFace X) v) (u := u) (d := d)
      (J := {1}) (by simp) (by simp) hw i j
    rw [unit_moment,unit_moment,← mul_sub,← sub_mul,abs_mul,abs_mul,
      abs_of_pos (show 0 < drop d 1 from sub_pos.mpr (hd 1)),abs_of_pos (by linarith : 0 < v i-v j)] at he
    linarith only [he,mul_lt_mul_of_pos_left ht (by linarith : 0 < v i-v j)]
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,finrank_prod,Subspace.dual_finrank_eq,dim_coord,finrank_self] at hh
  exact Nat.sub_le_iff_le_add.mpr hh

end ConvexReports.Approx
