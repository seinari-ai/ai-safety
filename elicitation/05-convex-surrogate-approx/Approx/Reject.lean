import Approx.Topology

/-!
# Approximate mode, with or without abstention

For an abstention worth τ, shifted exact abstention supplies the upper
bound. At τ>ε a shared accepted label cannot have zero mass. For mode,
request a coincidence that also preserves the maximum atom.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx
open Rewards Targets Targets.Sphere

variable {X Y : Type*} [Fintype X] [Fintype Y] {ε τ : ℝ} {m : ℕ}

def reject (Y : Type*) [Fintype Y] (τ : ℝ) : Option Y → Vector Y →ₗ[ℝ] ℝ
  | none => τ • Bands.total Y
  | some i => LinearMap.proj i

theorem reject_value (p : Law Y) (a : Option Y) : reject Y τ a p.val = Reject.score τ p.val a := by
  cases a
  · simp [reject,Bands.total_apply,p.property.2,Reject.score]
  rfl

theorem reject_shift (hε : 0 ≤ ε) (p : Law Y) : Reject.goal (τ+ε) p ⊆ near (reject Y τ) ε p.val := by
  intro a h b
  have hh := h b
  rw [reject_value,reject_value]
  cases a <;> cases b <;> simp only [Reject.score] at hh ⊢ <;> linarith

theorem supported_pair {e : X ↪ Y} {p q : Law X} (hd : Disjoint (supp p) (supp q))
    {i : Y} (h : 0 < (push e p).val i) (h' : 0 < (push e q).val i) : False := by
  obtain ⟨j,rfl,hj⟩ := push_supp e p h
  rw [push_val] at h'
  exact disjoint_left.mp hd hj (mem_filter.mpr ⟨mem_univ _,h'⟩)

theorem large (hε : (m:ℝ)*ε < 1) (p : Law X) (hp : ∀ i, p.val i ≤ ε) : m < #(supp p) := by
  exact Reject.support_size hε (p := p) (fun a => by cases a; exact le_rfl; exact hp _)

theorem heavy (hε : (m:ℝ)*ε < 1) (hn : Fintype.card X ≤ 2*m+1) (p q : Law X)
    (hd : Disjoint (supp p) (supp q)) : (∃ i, ε < p.val i) ∨ (∃ i, ε < q.val i) := by
  by_contra! h
  have hl := large hε p h.1
  have hr := large hε q h.2
  have hu := card_le_univ (supp p ∪ supp q)
  rw [card_union_of_disjoint hd] at hu
  omega

variable (Y) [Nonempty Y]

theorem face_size (m : ℕ) : ∃ k, 0 < k ∧ k ≤ Fintype.card Y ∧ k ≤ 2*m+1 ∧
    k-1 = min (Fintype.card Y-1) (2*m) := by
  have hp := Fintype.card_pos (α := Y)
  exact ⟨min (Fintype.card Y) (2*m+1),by omega,by omega,by omega,by omega⟩

theorem rejection_lower (hε : 0 ≤ ε) (ht : ε < τ) (hm : (m:ℝ)*(τ+ε) < 1) :
    min (Fintype.card Y-1) (2*m) ≤ dim (reject Y τ) hε := by
  obtain ⟨k,hk,hn,hk',he⟩ := face_size Y m
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin k) ≤ _ by simpa using hn)
  rw [← he,← Fintype.card_fin k,← dim_coord (dim (reject Y τ) hε)]
  apply radon _ (face (G := fun p => near (reject Y τ) ε p.val) e (via (spec _ hε)))
  intro p q hd
  apply Set.disjoint_left.mpr
  intro a ha hb
  cases a with
  | some i =>
    have hs (p : Law (Fin k)) (ha : some i ∈ near (reject Y τ) ε (push e p).val) :
        0 < (push e p).val i := by
      have hh := ha none
      rw [reject_value,reject_value] at hh
      simp only [Reject.score] at hh; linarith
    exact supported_pair hd (hs p ha) (hs q hb)
  | none =>
    rcases heavy hm (by simpa using hk') p q hd with ⟨i,hi⟩|⟨i,hi⟩
    · have hh := ha (some (e i))
      simp only [reject_value,Reject.score,push_val] at hh; linarith
    have hh := hb (some (e i))
    simp only [reject_value,Reject.score,push_val] at hh; linarith

/-- One-sided threshold shifting is optimal throughout every open stair. -/
theorem rejection (hε : 0 ≤ ε) (ht : ε < τ) (hl : (m:ℝ)*(τ+ε) < 1)
    (hr : 1 < (m+1:ℝ)*(τ+ε)) :
    dim (reject Y τ) hε = min (Fintype.card Y-1) (2*m) := by
  exact le_antisymm (minimal hε (can_of_both (enlarge (reject_shift hε)
    (Reject.staircase hl hr).1) (dim_coord _))) (rejection_lower Y hε ht hl)

def mode (Y : Type*) : Y → Vector Y →ₗ[ℝ] ℝ := LinearMap.proj

variable {Y}

def peak (p : Law Y) := univ.sup' univ_nonempty p.val

theorem peak_continuous : Continuous (peak (Y := Y)) := by
  have h := Continuous.finset_sup' (f := fun i (p : Law Y) => p.val i) univ_nonempty
    (fun i _ => (continuous_apply i).comp continuous_subtype_val)
  convert h using 1
  ext p
  simp [peak,Finset.sup'_apply]

omit [Nonempty Y] in
theorem peak_lower (e : X ↪ Y) (p : Law X) {i : Y}
    (ha : i ∈ near (mode Y) ε (push e p).val) :
    ∀ j, p.val j - ε ≤ (push e p).val i := by
  intro j
  have hh : (push e p).val (e j) - (push e p).val i ≤ ε := ha (e j)
  rw [push_val] at hh; linarith

theorem mode_lower (Y : Type*) [Fintype Y] [Nonempty Y] (hε : 0 ≤ ε) (ht : (m:ℝ)*ε < 1) :
    min (Fintype.card Y-1) (2*m) ≤ dim (mode Y) hε + 1 := by
  obtain ⟨k,hk,hn,hk',he⟩ := face_size Y m
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin k) ≤ _ by simpa using hn)
  rw [← he,← Fintype.card_fin k,← dim_coord (dim (mode Y) hε)]
  apply constrained peak peak_continuous _ (face (G := fun p => near (mode Y) ε p.val) e (via (spec _ hε)))
  intro p q hd hb
  apply Set.disjoint_left.mpr
  intro i hi hj
  have hh : ε < peak p := by
    rcases heavy ht (by simpa using hk') p q hd with ⟨j,hj⟩|⟨j,hj⟩
    · exact hj.trans_le (le_sup' _ (mem_univ j))
    rw [hb]; exact hj.trans_le (le_sup' _ (mem_univ j))
  have hp (p : Law (Fin k)) (h : ε < peak p) (ha : i ∈ near (mode Y) ε (push e p).val) :
      0 < (push e p).val i := by
    obtain ⟨j,_,he⟩ := exists_mem_eq_sup' univ_nonempty p.val
    exact lt_of_lt_of_le (sub_pos.mpr (h.trans_eq he)) (peak_lower e p ha j)
  exact supported_pair hd (hp p hh hi) (hp q (hh.trans_eq hb) hj)

/-- When all proper faces have a large atom, the constraint is free. -/
theorem mode_full (hε : 0 ≤ ε) (ht : ((Fintype.card Y-1:ℕ):ℝ)*ε < 1) :
    dim (mode Y) hε = Fintype.card Y-1 := by
  refine le_antisymm (minimal hε (can_of_both (enlarge (Γ := fun p : Law Y => winners p.val) (Δ := fun p => near (mode Y) ε p.val)
    (fun _ _ hi j => (sub_nonpos.mpr (hi j)).trans hε)
    (full_upper (fun v : Vector Y => v) (fun i => continuous_apply i))) (dim_coord _))) ?_
  rw [← dim_coord (dim (mode Y) hε)]
  apply radon _ (via (spec _ hε))
  intro p q hd
  have pos (p : Law Y) : 0 < #(supp p) := large (m := 0) (ε := 1) (by norm_num) p (Gate.prob p)
  have ht' := card_le_univ (supp p ∪ supp q)
  rw [card_union_of_disjoint hd] at ht'
  have hs (p : Law Y) (h : #(supp p) < Fintype.card Y) (i : Y) (hi : i ∈ near (mode Y) ε p.val) :
      i ∈ supp p := by
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hn => ?_⟩
    have hh := large ht p (fun j => by have he : p.val j - p.val i ≤ ε := hi j; linarith)
    omega
  exact Set.disjoint_left.mpr fun i hi hj => disjoint_left.mp hd
    (hs p (by have := pos q; omega) i hi) (hs q (by have := pos p; omega) i hj)

end ConvexReports.Approx
