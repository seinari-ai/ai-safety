import Sequential.Bandit

/-!
# Trajectory comparisons

A query chooses two trajectories. One binary verdict has a bias linear in
their utility difference. The allowed pairs can change from round to round.
A pointwise calibrated decision exists exactly when an allowed query list
connects the trajectories, ignoring edge orientation.
-/

noncomputable section
open ConvexReports Set Module Relation
open scoped Classical
namespace Sequential.Preference
open Bandit

variable {A : Type} [Fintype A]

def compare (q : A × A) : Vector A →ₗ[ℝ] Vector Unit :=
  LinearMap.pi fun _ => (LinearMap.proj q.1 : Vector A →ₗ[ℝ] ℝ) - LinearMap.proj q.2

def Connected (r : Finset (A × A)) := ∀ i j, EqvGen (fun x y => (x,y) ∈ r) i j

omit [Fintype A] in
theorem connected_iff (r : Finset (A × A)) : Connected r ↔
    ∀ x, (∀ j ∈ r, compare j x () = 0) → Rewards.tied LinearMap.proj x := by
  constructor
  · intro h x hx i j
    change x i = x j
    induction h i j with
    | rel a b he => exact sub_eq_zero.mp (hx (a,b) he)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h i j
    let R := fun a b => (a,b) ∈ r
    let f (b : A) : ℝ := if EqvGen R i b then 1 else 0
    have hf (p) (hp : p ∈ r) : compare p f () = 0 := by
      have he : EqvGen R p.1 p.2 := .rel _ _ hp
      have hv : EqvGen R i p.1 ↔ EqvGen R i p.2 :=
        ⟨fun g => .trans _ _ _ g he,fun g => .trans _ _ _ g (.symm _ _ he)⟩
      exact sub_eq_zero.mpr (show f p.1 = f p.2 by simp only [f,hv])
    have hh : f i = f j := h f hf i j
    by_contra hn
    have hn' : ¬ EqvGen R i j := hn
    simp [f,EqvGen.refl,hn'] at hh

variable [Nonempty A]

theorem pointwise (ss : List (Slot (A × A))) :
    (∃ p : Plan (binary compare).law A ss, p.calibrates (target LinearMap.proj)) ↔
    ∃ r, Picks ss r ∧ Connected r := by
  rw [scalar_iff]
  exact exists_congr fun r => and_congr_right fun _ => (connected_iff r).symm

theorem sequential (m : ℕ) :
    (∃ p : Plan (binary compare).law A (List.replicate m (free (A × A))),
        p.calibrates (target LinearMap.proj)) ↔ Fintype.card A - 1 ≤ m := by
  let a := Classical.arbitrary A
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨r,hr,he⟩ := finite_menu hp
    obtain ⟨F,hF,h⟩ := hr.reads compare
    have hs : Resolves (binary compare) _ (LinearMap.proj : Scores (Vector A) A) :=
      ⟨F,hF,fun x hx => he x (h x hx)⟩
    simpa [table_rank,total,free] using hs.approaches.rank_le a
  · intro hm
    let star := (Finset.univ.erase a).image (fun b => (b,a))
    have ht : star.card ≤ m := Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]; exact hm)
    obtain ⟨r,hr,he⟩ := free_cover m star ht
    refine scalar_iff.mpr ⟨r,hr,fun x hx i j => ?_⟩
    have same (b) : x b = x a := by
      by_cases h : b = a
      · rw [h]
      exact sub_eq_zero.mp (hx (b,a) (he (Finset.mem_image_of_mem (fun b => (b,a))
        (Finset.mem_erase.mpr ⟨h,Finset.mem_univ b⟩))))
    exact (same i).trans (same j).symm

/-- One verdict channel per report. Replacing a query by an adaptive choice
of pair leaves the worst-case number of reports unchanged. -/
theorem trajectories (H m : ℕ) :
    let T := Fin H → A
    (∃ p : Plan (binary compare).law T (List.replicate m (free (T × T))),
        p.calibrates (target LinearMap.proj)) ↔ Fintype.card A ^ H - 1 ≤ m := by
  simpa [Fintype.card_fun] using sequential (A := Fin H → A) m

end Sequential.Preference
