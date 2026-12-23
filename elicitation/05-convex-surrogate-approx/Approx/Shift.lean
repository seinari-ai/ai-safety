import Approx.Pin

/-! # Rejection with any additive budget on the open shifted stairs -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Targets Targets.Sphere

variable {X Y A B : Type*} [Fintype Y] [Nonempty Y] {τ ε δ : ℝ} {m : ℕ}

omit [Nonempty Y] in
theorem translate [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {R : A → Vector Y →ₗ[ℝ] ℝ} {S : B → Vector Y →ₗ[ℝ] ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (f : A → B)
    (h : ∀ (p : Law Y) a, a ∈ near R ε p.val → f a ∈ near S δ p.val) : dim S hδ ≤ dim R hε := by
  apply minimal
  obtain ⟨V,L,ψ,hL,hc⟩ := spec R hε
  refine ⟨V,L,f ∘ ψ,hL,fun p => ?_⟩
  obtain ⟨hf,u,η,hη,hg⟩ := hc p
  exact ⟨hf,u,η,hη,fun v hv => hg v fun he => hv (h p _ he)⟩

theorem mode_accept (hε : 0 ≤ ε) (ht : τ ≤ ε) : dim (reject Y τ) hε ≤ dim (mode Y) hε := by
  apply translate hε hε some
  intro p i hi a
  cases a with
  | none => rw [reject_value,reject_value]; exact (sub_le_self _ (p.property.1 i)).trans ht
  | some j => exact hi j

theorem mode_erase (hε : 0 ≤ ε) (he : ε ≤ δ) (ht : τ+ε ≤ δ) :
    dim (mode Y) (hε.trans he) ≤ dim (reject Y τ) hε := by
  apply translate hε (hε.trans he) (fun a => a.getD (Classical.arbitrary Y))
  intro p a ha i
  have hh := ha (some i)
  cases a with
  | some j => exact hh.trans he
  | none =>
    simp only [reject_value,Reject.score] at hh
    exact (sub_le_self _ (p.property.1 _)).trans (show p.val i ≤ δ by linarith)

theorem free_reject (hε : 0 ≤ ε) (ht : τ ≤ 0) : dim (reject Y τ) hε = dim (mode Y) hε :=
  le_antisymm (mode_accept hε (ht.trans hε)) (mode_erase hε le_rfl (by linarith))

theorem universal_reject (hε : 0 ≤ ε) (ht : 1 ≤ τ+ε) : dim (reject Y τ) hε = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply minimal
  refine can_of_both (Targets.zero none ?_) (dim_coord _)
  intro p a
  cases a with
  | none => rwa [sub_self]
  | some j => simp only [reject_value,Reject.score]; linarith [Gate.prob p j]

namespace Pin

theorem small (hε : 0 ≤ ε) (hm : (m:ℝ)*(τ+ε) < 1) (hn : Fintype.card Y ≤ 2*m+1)
    (he : ((Fintype.card Y-1:ℕ):ℝ)*ε < 1) : Fintype.card Y-1 ≤ dim (reject Y τ) hε := by
  rw [← dim_coord (dim (reject Y τ) hε)]
  apply radon _ (via (spec _ hε))
  intro p q hd
  have pos (p : Law Y) := large (m := 0) (ε := 1) (by norm_num) p (Gate.prob p)
  have ht := card_le_univ (supp p ∪ supp q)
  rw [card_union_of_disjoint hd] at ht
  refine Set.disjoint_left.mpr fun a ha hb => ?_
  cases a with
  | some i =>
    have hs (p : Law Y) (h : #(supp p) < Fintype.card Y)
        (hi : some i ∈ near (reject Y τ) ε p.val) : i ∈ supp p := by
      refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun h₀ => ?_⟩
      have hh := large he p (fun j => by have hz : p.val j - p.val i ≤ ε := hi (some j); linarith)
      omega
    exact disjoint_left.mp hd (hs p (by have := pos q; omega) ha) (hs q (by have := pos p; omega) hb)
  | none =>
    rcases heavy hm hn p q hd with ⟨j,hj⟩|⟨j,hj⟩
    · have hh := ha (some j); simp only [reject_value,Reject.score] at hh; linarith
    have hh := hb (some j); simp only [reject_value,Reject.score] at hh; linarith

theorem joint (hε : 0 ≤ ε) (ht : 0 ≤ τ) (hm : (m:ℝ)*(τ+ε) < 1) :
    min (dim (mode Y) hε) (2*m) ≤ dim (reject Y τ) hε := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simp
  have ha := mode_lower Y (show 0 ≤ τ+ε by positivity) hm
  have hb := mode_erase (Y := Y) hε (show ε ≤ τ+ε by linarith) le_rfl
  rcases le_or_gt (2*m+2) (Fintype.card Y) with hn|hn
  · rcases lt_or_ge ((m+1:ℝ)*ε) 1 with he|he
    · exact (min_le_right ..).trans (lower Y hε hm he hn)
    have := mode_upper Y hε he; omega
  have hn' : Fintype.card Y ≤ 2*m+1 := by omega
  rcases lt_or_ge (((Fintype.card Y-1:ℕ):ℝ)*ε) 1 with he|he
  · rw [mode_full hε he]; exact (min_le_left ..).trans (small hε hm hn' he)
  have hk : 3 ≤ Fintype.card Y := by
    by_contra! h
    have ha : ((Fintype.card Y-1:ℕ):ℝ) ≤ m := by exact_mod_cast (show Fintype.card Y-1 ≤ m by omega)
    exact hm.not_ge (he.trans (mul_le_mul ha (by linarith) hε (by positivity)))
  have := first_drop hε hk he; omega

end Pin

/-- Above the error, keep the alphabet cap; below or at it, replace this
    cap by the exact mode dimension at the original error. -/
def cap (Y : Type*) [Fintype Y] [Nonempty Y] (τ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : ℕ :=
  if ε < τ then Fintype.card Y-1 else dim (mode Y) hε

theorem reject_floor (hε : 0 ≤ ε) (ht : 0 ≤ τ) (hl : (m:ℝ)*(τ+ε) < 1) :
    min (cap Y τ hε) (2*m) ≤ dim (reject Y τ) hε := by
  unfold cap; split
  · exact rejection_lower Y hε ‹_› hl
  exact Pin.joint hε ht hl

theorem reject_open_upper (hε : 0 ≤ ε) (hl : (m:ℝ)*(τ+ε) < 1) (hr : 1 < (m+1:ℝ)*(τ+ε)) :
    dim (reject Y τ) hε ≤ min (cap Y τ hε) (2*m) := by
  have hu : dim (reject Y τ) hε ≤ min (Fintype.card Y-1) (2*m) :=
    minimal hε (can_of_both (enlarge (reject_shift hε) (Reject.staircase hl hr).1) (dim_coord _))
  unfold cap; split
  · exact hu
  exact le_min (mode_accept hε (by linarith)) (hu.trans (min_le_right ..))

theorem reject_open (hε : 0 ≤ ε) (ht : 0 ≤ τ)
    (hl : (m:ℝ)*(τ+ε) < 1) (hr : 1 < (m+1:ℝ)*(τ+ε)) :
    dim (reject Y τ) hε = min (cap Y τ hε) (2*m) :=
  le_antisymm (reject_open_upper hε hl hr) (reject_floor hε ht hl)

/-- A one-step bracket at the reciprocal endpoints; exact if capped. -/
theorem reject_endpoint (hε : 0 < ε) (ht : 0 ≤ τ) (he : (m+1:ℝ)*(τ+ε) = 1) :
    min (cap Y τ hε.le) (2*m) ≤ dim (reject Y τ) hε.le ∧
    dim (reject Y τ) hε.le ≤ min (cap Y τ hε.le) (2*m+2) := by
  refine ⟨reject_floor hε.le ht (by linarith),?_⟩
  have hh : 1 / ((m:ℝ)+2) < τ+ε := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨s,hs,hu⟩ := exists_between (max_lt (show τ < τ+ε by linarith) hh)
  have hp : 0 ≤ s-τ := sub_nonneg.mpr (le_max_left .. |>.trans hs.le)
  have hl : ((m+1:ℕ):ℝ)*(τ+(s-τ)) < 1 := by
    push_cast
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left (show τ+(s-τ) < τ+ε by linarith) (by positivity)) he
  have hr : 1 < (((m+1:ℕ):ℝ)+1)*(τ+(s-τ)) := by
    have hx := (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+2)).mp ((le_max_right ..).trans_lt hs)
    push_cast; linarith
  have ha : dim (reject Y τ) hε.le ≤ min (Fintype.card Y-1) (2*m+2) := by
    rw [show 2*m+2 = 2*(m+1) by omega]
    exact (antitone hp (by linarith : s-τ ≤ ε)).trans (minimal hp
      (can_of_both (enlarge (reject_shift hp) (Reject.staircase hl hr).1) (dim_coord _)))
  unfold cap; split
  · exact ha
  exact le_min (mode_accept hε.le (by linarith)) (ha.trans (min_le_right ..))

end ConvexReports.Approx
