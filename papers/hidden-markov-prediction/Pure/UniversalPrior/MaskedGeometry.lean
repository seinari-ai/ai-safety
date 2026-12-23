import Pure.UniversalPrior.MaskedRound
import Pure.UniversalPrior.MaskedLegal

/-! At each step the largest next chunk is smaller than 1/32 of
an early block in the smallest current chunk. -/
namespace UniversalPrior.Masked
open Weak MeasureTheory
open scoped Classical

theorem block_clopen (w : System) (i n : ℕ) : IsClopen (block w i n) := by
  let F := (layerWords n).toFinset.filter (live w)
  have e : block w i n = ⋃ y ∈ F, Weak.cyl (w.cell i y) := by
    ext α
    rw [Set.mem_iUnion₂]
    constructor
    · exact fun h => ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (in_layerWords.mpr List.length_ofFn),h.1⟩,h.2⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨hF,hl⟩ := Finset.mem_filter.mp hy
      have he : pref α n = y := by
        rw [← in_layerWords.mp (List.mem_toFinset.mp hF)]
        exact sub_cyl ((List.prefix_append _ _).trans (w.inside i y)) h
      change live w (pref α n) ∧ α ∈ Weak.cyl (w.cell i (pref α n))
      rw [he]; exact ⟨hl,h⟩
  rw [e]; exact isClopen_biUnion_finset fun _ _ => cyl_clopen _

theorem block_bit {w : System} {i n : ℕ} {α : Path} (ha : α ∈ block w i n) : α n = w.x := by
  have hx := sub_cyl (w.inside _ _) ha.2
  have len : (pref α n).length = n := List.length_ofFn
  rw [cyl_iff.mp hx n (by simp [len]),List.getElem_append_right len.le]; simp [len]

theorem closed_sclear (w : System) (i : ℕ) (l : List Mask) : IsClosed (sclear w i l) := by
  have e : sclear w i l = ⋂ h ∈ l, (sban w i h)ᶜ := by ext; simp [sclear]
  rw [e]; refine isClosed_iInter fun h => isClosed_iInter fun _ => ?_
  exact (((cyl_clopen _).isOpen.sdiff (block_clopen w _ _).isClosed).inter
    (closedList_clopen h.2.2).isOpen).isClosed_compl

private theorem margin (w : System) (i : ℕ) (x : Word) (hp : 0 < w.μ x) :
    1/(2:ℝ)^(w.base*(x.length + (span i+w.gap))+5) ≤ w.slack i/32 * mass w (Weak.cyl x) := by
  have h := mul_le_mul (w.small x hp) (w.margin i) (by positivity) hp.le
  rw [mass,w.cylinder,pow_add,Nat.mul_add,pow_add,← one_div_mul_one_div,← one_div_mul_one_div]
  linarith only [h]

theorem request_bound (w : System) {i v j} {x : Word} (hx : x.length = depth w i v j) (hp : 0 < w.μ x) :
    1/((prec w i v j:ℝ)+1) ≤ w.slack i/32 * mass w (Weak.cyl x) := by
  refine le_trans ?_ (margin w i x hp)
  rw [hx,prec]; push_cast
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by norm_num))

def exponent (w : System) (i : ℕ) (v : Round) (j : ℕ) := w.base*(level w i v j + (span i+w.gap))+5

theorem chunk_bound (w : System) {i v j} {x : Word} (hx : x.length = depth w i v j) :
    mass w (Weak.cyl x) ≤ 1/(2:ℝ)^exponent w i v j := by
  rw [mass,w.cylinder]; exact w.large x _ hx

theorem geometric_budget (w : System) (i : ℕ) (v : Round) (j : ℕ) {x : Word} (hx : x.length = level w i v j) (hp : 0 < w.μ x)
    (A : ℕ → Set Path) (ha : ∀ k, mass w (A k) ≤ 1/(2:ℝ)^exponent w i v k) :
    mass w (⋃ n, A (j+n)) ≤ w.slack i/16 * mass w (Weak.cyl x) := by
  let c := w.slack i/32 * mass w (Weak.cyl x)
  have hs : HasSum (fun n : ℕ => c * (1/2:ℝ)^n) (w.slack i/16 * mass w (Weak.cyl x)) := by
    rw [show w.slack i/16 * mass w (Weak.cyl x) = c * (1-1/2)⁻¹ by unfold c; ring]
    exact (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left c
  refine union_of_hasSum w.ν hs fun n => (ha (j+n)).trans ?_
  have he : exponent w i v j + n ≤ exponent w i v (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl := Nat.mul_le_mul_left w.base (Nat.add_le_add_right (level_grows w i v (j+n)) (span i+w.gap))
      rw [show level w i v (j+n)+1+(span i+w.gap) = level w i v (j+n)+(span i+w.gap)+1 by omega,Nat.mul_succ] at hl
      have := w.base_pos
      unfold exponent at ih ⊢; rw [← Nat.add_assoc j n 1]; omega
  have hm : 1/(2:ℝ)^exponent w i v j ≤ c := by simpa only [hx,exponent] using margin w i x hp
  refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)).trans ?_
  rw [pow_add,← one_div_mul_one_div,one_div_pow]; exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem tail_budget (w : System) {B : SBatches} (ho : ∀ i v j, (B i v j).length ≤ 1)
    (hshape : ∀ i v j h, h ∈ B i v j → h.1.length = depth w i v j)
    (i : ℕ) (v : Round) (j : ℕ) {x : Word} (hx : x.length = level w i v j) (hp : 0 < w.μ x) :
    mass w (⋃ n : ℕ, (sclear w i (B i v (j+n)))ᶜ) ≤ w.slack i/16 * mass w (Weak.cyl x) := by
  apply geometric_budget w i v j hx hp (fun k => (sclear w i (B i v k))ᶜ)
  intro k
  by_cases hh : ∃ h, h ∈ B i v k
  · obtain ⟨h,hh⟩ := hh
    apply le_trans _ (chunk_bound w (hshape _ _ _ _ hh))
    rw [batch_one (ho _ _ _) hh]
    refine measureReal_mono ?_
    intro α hα
    by_contra hn
    exact hα (fun z hz hb => hn (by rw [List.mem_singleton.mp hz] at hb; exact hb.1.1))
  · have he : B i v k = [] := by_contra fun bad => hh (List.exists_mem_of_ne_nil _ bad)
    simp [he,sclear,mass]

end UniversalPrior.Masked
