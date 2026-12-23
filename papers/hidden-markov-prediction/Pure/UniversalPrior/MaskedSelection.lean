import Pure.UniversalPrior.MaskedFunding
import Pure.UniversalPrior.RawEnd

/-! A positive share of the opposite bit is enough. Choose the price after
mixing the columns, absorbing this share into the accuracy request. -/
namespace UniversalPrior.Masked
open Weak Primrec
variable {M : Word → ℝ}

/-- Reindex the mixture by the certified uniform upper bound on cell mass. -/
private theorem affordable (w : System) (hu : Universal M) (V : ℕ → Word → ℝ)
    (hl : Lower (fun z : ℕ × Word => V z.1 z.2)) (hs : ∀ i, Semimeasure (V i)) {δ : ℝ} (hd : 0 < δ) :
    ∃ i a, 0 < a ∧ price w i < δ * w.sibling * a ∧ ∀ x, a * V i x ≤ M x := by
  obtain ⟨idx,hi,bound⟩ := w.ρ_bound
  obtain ⟨k,a,_,ha,hb,hdom⟩ := Atomless.select_scale hu (fun k => V (idx k))
    (hl.pull ((hi.comp fst).pair snd)) (fun k => hs _) (mul_pos hd w.sibling_pos)
  exact ⟨idx k,a,ha,(mul_le_mul_of_nonneg_left (bound k) (by norm_num : (0:ℝ) ≤ 16)).trans_lt hb,hdom⟩

theorem selection (w : System) {T K : Event} {W : Path → Prop} (hu : Universal M) (legal : Legal w T K)
    (ht : REPred (fun z : ℕ × Round × Word => T z.1 z.2.1 z.2.2))
    (hk : REPred (fun z : ℕ × Round × Word => K z.1 z.2.1 z.2.2))
    (hit : ∀ i, ∃ v α, reach w K i v ∧ W α ∧ ∀ N : ℕ, ∃ n ≥ N,
      T i v (pref α n) ∧ ¬ charge w M i v (pref α n) ∧ α n = w.x ∧ w.good (pref α n))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ α, W α ∧ ∀ N : ℕ, ∃ n ≥ N, raw M α n < δ ∧ normalized M α n < δ ∧ α n = w.x ∧ w.row (pref α n) ∧ w.good (pref α n) := by
  obtain ⟨V,hl,hs,hf⟩ := funding w legal ht hk
  obtain ⟨i,a,ha,hprice,hdom⟩ := affordable w hu V hl hs hd
  obtain ⟨v,α,hv,hw,hit⟩ := hit i
  refine ⟨α,hw,fun N => ?_⟩
  obtain ⟨n,hn,hissued,hno,hbit,hgood⟩ := hit N
  have hres := (mul_le_mul_of_nonneg_left (hf i v _ hv hissued) ha.le).trans (hdom _)
  obtain ⟨hrow,hpos⟩ := legal.valid _ _ _ hissued
  have res := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w.sib_mass _ hgood)
    (scale_pos w i v.2).le) ha.le).trans hres
  let y := pref α n
  have hlt : M (y++[w.x]) < δ * M (y++[!w.x]) := by
    refine (le_of_not_gt hno).trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left res hd.le))
    have hp := mul_lt_mul_of_pos_right hprice (mul_pos (scale_pos w i v.2) hpos)
    linarith only [hp]
  have hb : M (y++[!w.x]) ≤ M (y++[false]) + M (y++[true]) := by
    cases w.x
    · exact le_add_of_nonneg_left (hu.1.nonneg _)
    · exact le_add_of_nonneg_right (hu.1.nonneg _)
  have hsum := hlt.trans_le (mul_le_mul_of_nonneg_left hb hd.le)
  refine ⟨n,hn,?_,?_,hbit,hrow,hgood⟩
  · rw [raw,pref_succ,hbit]
    exact (div_lt_iff₀ (hu.pos _)).mpr (hsum.trans_le (mul_le_mul_of_nonneg_left (hu.1.step _) hd.le))
  · rw [normalized,pref_succ,hbit]
    exact (div_lt_iff₀ (add_pos (hu.pos _) (hu.pos _))).mpr hsum

#print axioms selection
end UniversalPrior.Masked
