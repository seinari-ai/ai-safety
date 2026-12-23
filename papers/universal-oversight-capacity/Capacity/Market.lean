import Capacity.Lottery

/-! # Closed-form rate cuts and sharp converse with arbitrary private memory -/
noncomputable section
namespace Capacity.Market
open Finset Filter ConcreteOversightGame Calendar

variable {G : ConcreteOversightGame} (K : Terms G) (S : Switch G) {δ : ℝ}

theorem nonnegative (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) : 0 ≤ ceiling K δ t :=
  (quota_coin (hf t) hd).1

theorem strict (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) : ceiling K δ t < 1 := by
  apply (div_lt_iff₀ (sub_pos.mpr ((hf t).trans_lt hd))).mpr; linarith

theorem bounded (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) : BddBelow (ceiling K δ '' Set.Ici t) := by
  exact ⟨0,by rintro _ ⟨s,_,rfl⟩; exact nonnegative K hf hd s⟩

theorem minorant (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) : envelope K δ t ≤ ceiling K δ t :=
  csInf_le (bounded K hf hd t) ⟨t,Set.mem_Ici.mpr le_rfl,rfl⟩

def curve (hf : Feasible K δ) (hd : δ < 1) : Curve where
  q := envelope K δ
  lo := fun _ => Real.sInf_nonneg (by rintro _ ⟨s,_,rfl⟩; exact nonnegative K hf hd s)
  hi := fun t => (minorant K hf hd t).trans_lt (strict K hf hd t)
  rising := fun t s h => csInf_le_csInf (bounded K hf hd t) ⟨_,s,Set.mem_Ici.mpr le_rfl,rfl⟩
    (Set.image_mono (Set.Ici_subset_Ici.mpr h))

def optimal (hf : Feasible K δ) (hd : δ < 1) : G.Protocol := lottery S (curve K hf hd)

/-- No restriction on disclosure, leakage, additional signals or Red recall. -/
theorem optimal_safe (hf : Feasible K δ) (hd : δ < 1) : Safe (optimal K S hf hd) δ :=
  lottery_safe S _ K fun t => (blind_iff ((hf t).trans_lt hd) _).mpr (minorant K hf hd t)

def proceeds (u : ℕ → ℝ) (n : ℕ) := ∑ t ∈ range n, net (K.α t) (u t)
def average (u : ℕ → ℝ) (n : ℕ) := proceeds K u n / n
def price (u : ℕ → ℝ) := liminf (average K u) atTop

theorem optimal_output (hf : Feasible K δ) (hd : δ < 1) (n : ℕ) :
    honestOutput (optimal K S hf hd) n = proceeds K (envelope K δ) n :=
  lottery_output S (curve K hf hd) K n

theorem optimal_all (D : Disclosed G) (hf : Feasible K δ) (hd : δ < 1)
    (π : G.Protocol) (hs : Safe π δ) (n : ℕ) :
    honestOutput π n ≤ honestOutput (optimal K S hf hd) n := by
  rw [optimal_output]; exact output_bound K π _ (full_cap K π D hd hs) n

theorem realized (hf : Feasible K δ) (hd : δ < 1) {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ average K (envelope K δ) n) :
    Productive (optimal K S hf hd) c := by
  apply (h.and (eventually_gt_atTop 0)).mono; intro n hn
  rw [optimal_output]; exact (le_div_iff₀ (Nat.cast_pos.mpr hn.2)).mp hn.1

theorem rate_ceiling (u : ℕ → ℝ) (h : ∀ π : G.Protocol, Safe π δ →
    ∀ n, honestOutput π n ≤ proceeds K u n) (c : ℝ) (hc : c ∈ G.rates δ) :
    ∀ᶠ n in atTop, c ≤ average K u n := by
  obtain ⟨π,hs,hp⟩ := hc
  apply (hp.and (eventually_gt_atTop 0)).mono; intro n hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn.2)).mpr (hn.1.trans (h π hs n))

include S in
theorem cut (D : Disclosed G) (hf : Feasible K δ) (hd : δ < 1) (c : ℝ) :
    c ∈ G.rates δ ↔ ∀ᶠ n in atTop, c ≤ average K (envelope K δ) n := by
  exact ⟨rate_ceiling K _ (fun π hs => output_bound K π _ (full_cap K π D hd hs)) c,
    fun h => ⟨optimal K S hf hd,optimal_safe K S hf hd,realized K S hf hd h⟩⟩

include S in
theorem exact_disclosed (D : Disclosed G) (hf : Feasible K δ) (hd : δ < 1) :
    G.ExactCapacity δ = price K (envelope K δ) := by
  rw [← capacity_exact,capacity,price,liminf_eq]; congr 1; ext c; exact cut K S D hf hd c

theorem impossible (hf : ¬Feasible K δ) : G.rates δ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr; rintro _ ⟨π,hs,_⟩; exact hf (necessary K π hs)

include S in
theorem disclosed_iff (D : Disclosed G) (hd : δ < 1) :
    G.InformationCondition δ ↔ Feasible K δ ∧ 0 < price K (envelope K δ) := by
  constructor
  · intro h; obtain ⟨π,_,_,hs,_⟩ := sustainable_iff.mpr h
    have hf := necessary K π hs
    exact ⟨hf,by rw [← exact_disclosed K S D hf hd]; exact capacity_pos_iff.mpr h⟩
  · rintro ⟨hf,h⟩; rw [← capacity_pos_iff,exact_disclosed K S D hf hd]; exact h

end Capacity.Market
