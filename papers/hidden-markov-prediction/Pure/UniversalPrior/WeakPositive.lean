import Pure.UniversalPrior.WeakRound
import Pure.UniversalPrior.WeakGuard
import Pure.UniversalPrior.WeakSurvivors

/-! A positive round for each scale. The paid cuts can overlap: quote_union
charges their union by the supremum over finite prefix-free bills. The mass
of all permanent bans after a priority is at most ρ/16 of its chunk. -/
namespace UniversalPrior.Weak
open MeasureTheory
open scoped Classical
variable {M : Word → ℝ} {P : ℕ → Set Path} {T K : Event} {B : Batches}

private theorem zeros_iff {α : Path} {i n : ℕ} :
    α ∈ cyl (early i (pref α n)) ↔ α ∈ zeros n (span i) := by
  simp only [cyl_iff,early,bits_zero]
  have len : (pref α n).length = n := List.length_ofFn
  constructor
  · intro h j hj hk
    have H := h j (by simpa [len] using hk)
    rw [List.getElem_append_right (by rwa [len]),List.getElem_replicate] at H
    exact H
  · intro h j hj
    simp only [List.length_append,len,List.length_replicate] at hj
    by_cases hj' : j < n
    · rw [List.getElem_append_left (by rwa [len])]; simp [pref]
    · rw [List.getElem_append_right (by rw [len]; omega),List.getElem_replicate]
      exact h j (by omega) hj

theorem ban_eq (i : ℕ) (h : Hole) : ban i h = cyl h.1 \ zeros h.2 (span i) := by
  ext; simp [ban,zeros_iff]

theorem closed_zone (K : Event) (i : ℕ) (v : Round) : IsClosed (zone K i v) := by
  have e : zone K i v = cyl v.1 ∩ ⋂ y, ⋂ _ : K i v y, (cyl y)ᶜ := by ext; simp [zone]
  rw [e]; exact (cyl_clopen _).isClosed.inter (isClosed_iInter fun y => isClosed_iInter fun _ =>
    (cyl_clopen y).isOpen.isClosed_compl)

theorem closed_clear (i : ℕ) (l : List Hole) : IsClosed (clear i l) := by
  have e : clear i l = ⋂ h ∈ l, (ban i h)ᶜ := by ext; simp [clear]
  rw [e]; refine isClosed_iInter fun h => isClosed_iInter fun _ => ?_
  rw [ban_eq]; exact ((cyl_clopen _).isOpen.sdiff (zeros_clopen _ _).isClosed).isClosed_compl

theorem closed_remnant (K : Event) (B : Batches) (i : ℕ) (v : Round) :
    IsClosed (remnant K B i v) := by
  have e : remnant K B i v = zone K i v ∩ ⋂ j, clear i (B i v j) := by ext; simp [remnant]
  rw [e]; exact (closed_zone _ _ _).inter (isClosed_iInter fun j => closed_clear _ _)

def tailBans (B : Batches) (i : ℕ) (v : Round) (j : ℕ) :=
  ⋃ n : ℕ, (clear i (B i v (j+n)))ᶜ

private theorem ban_budget (ho : ∀ i v j, (B i v j).length ≤ 1)
    (hs : ∀ i v j h, h ∈ B i v j → h.1.length = depth i v j) (i : ℕ) (v : Round) (j : ℕ) :
    mass (clear i (B i v j))ᶜ ≤ 1/(2:ℝ)^depth i v j := by
  have hl := ho i v j
  cases e : B i v j with
  | nil => simp [clear,mass]
  | cons h l =>
    have he : l = [] := by simpa [e] using hl
    subst l
    have eq : (clear i [h])ᶜ = ban i h := by ext; simp [clear]
    rw [eq,← (hs i v j h (by simp [e])),← cyl_mass]
    exact measureReal_mono Set.sdiff_subset

theorem geometric_budget (i : ℕ) (v : Round) (j : ℕ) (A : ℕ → Set Path)
    (ha : ∀ k, mass (A k) ≤ 1/(2:ℝ)^depth i v k) :
    mass (⋃ n : ℕ, A (j+n)) ≤ ρ i/16 * (1/(2:ℝ)^(v.1.length + (span i+5)*j)) := by
  let d := v.1.length + (span i+5)*j
  let c := ρ i/32 * (1/(2:ℝ)^d)
  have hs : HasSum (fun n : ℕ => c * (1/2:ℝ)^n) (ρ i/16 * (1/(2:ℝ)^d)) := by
    rw [show ρ i/16 * (1/(2:ℝ)^d) = c * (1-1/2)⁻¹ by unfold c; ring]
    exact (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left c
  refine mass_union_of_hasSum hs fun n => (ha (j+n)).trans ?_
  have hd : d + (span i+5) + n ≤ depth i v (j+n) := by
    unfold d depth
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have : n ≤ (span i+5)*n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)).trans_eq ?_
  rw [pow_add,pow_add,pow_add,div_pow,one_pow]; unfold c ρ; ring

theorem tail_budget (ho : ∀ i v j, (B i v j).length ≤ 1)
    (hshape : ∀ i v j h, h ∈ B i v j → h.1.length = depth i v j) (i : ℕ) (v : Round) (j : ℕ) :
    mass (tailBans B i v j) ≤ ρ i/16 * (1/(2:ℝ)^(v.1.length + (span i+5)*j)) := by
  exact geometric_budget i v j _ (ban_budget ho hshape i v)

private theorem past_full {α : Path} {i j : ℕ} {v : Round} (ha : α ∈ clear i (past (B i v) j))
    {k : ℕ} (hk : k < j) : α ∈ clear i (B i v k) :=
  fun h hh => ha h (List.mem_flatMap.mpr ⟨k,by simpa using hk,hh⟩)

theorem scale_pos (i k : ℕ) : 0 < scale i k := by
  have : 0 < 1 - ρ i := by linarith [ρ_le i]
  unfold scale; positivity

theorem law_pos (x : Word) : 0 < FairCoin.law x := by unfold FairCoin.law; positivity

private theorem gain {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (i : ℕ) :
    a + price i/2 < (price i + (1-ρ i)*a) * (1-ρ i/16) := by
  have hp := ρ_pos i
  have he := ρ_le i
  have hl := mul_le_of_le_one_right hp.le ha'
  have hu : price i + (1-ρ i)*a ≤ 2 := by unfold price; nlinarith
  unfold price at *
  linarith only [hp,hl,mul_le_mul_of_nonneg_left hu hp.le]

private theorem restarts_pay (hg : Legal T K) (hpays : ∀ i v y, K i v y → charge M i v y) (hu : Universal M) {i : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ v, reach K i v → a * (scale i v.2 * FairCoin.law v.1) ≤ M v.1)
    {v : Round} (hv : reach K i v) :
    ((price i + (1-ρ i)*a) * scale i v.2) * mass (opens (K i v)) ≤ M v.1 := by
  have hn : 0 < 1 - ρ i := by linarith [ρ_le i]
  have hp : 0 < price i := mul_pos (by norm_num) (ρ_pos i)
  refine quote_union hu.1 (mul_pos (add_pos_of_pos_of_nonneg hp (mul_nonneg hn.le ha)) (scale_pos _ _)) ?_
  intro y hy
  refine ⟨hg.root i v y (hg.issued i v y hy),?_⟩
  have hf := (hpays i v y hy).le
  have ht := hl (restart v y) (hv.tail ⟨y,hy,rfl⟩)
  have he : FairCoin.law (y++[true]) = FairCoin.law y / 2 := by simp [FairCoin.law,pow_succ,div_eq_mul_inv,mul_comm]
  simp only [restart,scale,pow_succ,he] at ht
  unfold scale at hf ⊢
  linarith only [ht,hf,hu.1.step y]

theorem positive_budget (hg : Legal T K) (hpays : ∀ i v y, K i v y → charge M i v y)
    (ho : ∀ i v j, (B i v j).length ≤ 1) (hshape : ∀ i v j h, h ∈ B i v j → h.1.length = depth i v j)
    (hu : Universal M) (i : ℕ) :
    ∃ v, reach K i v ∧ 0 < mass (remnant K B i v) := by
  let f := fun v : Round => M v.1 / (scale i v.2 * FairCoin.law v.1)
  let S := f '' {v | reach K i v}
  have hinit : f initial ∈ S := ⟨initial,Relation.ReflTransGen.refl,rfl⟩
  have hh (v : Round) := mul_pos (scale_pos i v.2) (law_pos v.1)
  have h0 : 0 ∈ lowerBounds S := by
    rintro _ ⟨v,_,rfl⟩; exact div_nonneg (hu.1.nonneg _) (hh v).le
  have hs : IsGLB S (sInf S) := isGLB_csInf ⟨_,hinit⟩ ⟨0,h0⟩
  have ha : 0 ≤ sInf S := hs.2 h0
  have ha' : sInf S ≤ 1 := (hs.1 hinit).trans (by simpa [f,initial,scale,FairCoin.law] using hu.1.root)
  have hl (v : Round) (hv : reach K i v) : sInf S * (scale i v.2 * FairCoin.law v.1) ≤ M v.1 :=
    (le_div_iff₀ (hh v)).mp (hs.1 ⟨v,hv,rfl⟩)
  have hp : 0 < price i := mul_pos (by norm_num) (ρ_pos i)
  obtain ⟨_,⟨v,hv,rfl⟩,hlt⟩ := (isGLB_lt_iff hs).mp (lt_add_of_pos_right _ (half_pos hp))
  refine ⟨v,hv,?_⟩
  by_contra! bad
  have sub : cyl v.1 ⊆ remnant K B i v ∪ tailBans B i v 0 ∪ opens (K i v) := by
    intro α hx
    apply or_iff_not_imp_right.mpr; intro hn
    apply or_iff_not_imp_right.mpr; intro ht
    exact ⟨⟨hx,fun y hy hc => hn ⟨y,hy,hc⟩⟩,fun j => by
      by_contra hj; exact ht (Set.mem_iUnion.mpr ⟨j,by simpa using hj⟩)⟩
  have hlow : (1-ρ i/16) * FairCoin.law v.1 ≤ mass (opens (K i v)) := by
    have h : mass (cyl v.1) ≤ mass (remnant K B i v) + mass (tailBans B i v 0) + mass (opens (K i v)) :=
      (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    have ht := tail_budget ho hshape i v 0
    simp only [Nat.mul_zero,Nat.add_zero] at ht
    rw [cyl_mass] at h
    unfold FairCoin.law; linarith only [bad,h,ht]
  have hn := mul_pos (add_pos_of_pos_of_nonneg hp (mul_nonneg (by linarith [ρ_le i] : 0 ≤ 1-ρ i) ha)) (scale_pos i v.2)
  have hk := (mul_le_mul_of_nonneg_left hlow hn.le).trans (restarts_pay hg hpays hu ha hl hv)
  have hm := (div_lt_iff₀ (hh v)).mp hlt
  linarith only [hm,hk,mul_lt_mul_of_pos_right (gain ha ha' i) (hh v)]

theorem batch_one {X : Type} {l : List X} {h : X} (hl : l.length ≤ 1) (hh : h ∈ l) : l = [h] := by
  cases l with
  | nil => simp at hh
  | cons a l =>
    have : l = [] := by simpa using hl
    subst l; simp_all

private theorem survivors (hr : Ready M P T K B) (i : ℕ) (v : Round) (j : ℕ) (h : Hole)
    (hh : h ∈ B i v j) : 0 < mass ((P j ∩ remnant K B i v) ∩ cyl h.1) := by
  let A := ((P j ∩ zone K i v) ∩ clear i (past (B i v) j)) ∩ cyl h.1
  let L := cyl h.1 ∩ zeros h.2 (span i)
  have hl : mass L = ρ i * mass (cyl h.1) := zeros_mass (hr.shape i v j h hh).2 _
  have ht : mass (tailBans B i v (j+1)) ≤ ρ i/16 * mass (cyl h.1) := by
    rw [cyl_mass,(hr.shape i v j h hh).1]; exact tail_budget hr.one (fun i v j h hh => (hr.shape i v j h hh).1) i v (j+1)
  have he : mass (A ∪ L) + mass (A ∩ L) = mass A + mass L :=
    measureReal_union_add_inter ((cyl_clopen _).isClosed.inter (zeros_clopen _ _).isClosed).measurableSet
  have hb : mass (A ∪ L) ≤ mass (cyl h.1) :=
    measureReal_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_left)
  have sub : A ∩ L ⊆ ((P j ∩ remnant K B i v) ∩ cyl h.1) ∪ tailBans B i v (j+1) := by
    rintro α ⟨⟨⟨⟨hp,hz⟩,hc⟩,hx⟩,_,hz'⟩
    apply or_iff_not_imp_right.mpr; intro hn
    refine ⟨⟨hp,hz,fun k => ?_⟩,hx⟩
    rcases lt_trichotomy k j with hk|rfl|hk
    · exact past_full hc hk
    · rw [batch_one (hr.one _ _ _) hh]
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [ban_eq]; exact fun e => e.2 hz'
    · by_contra bad
      exact hn (Set.mem_iUnion.mpr ⟨k-(j+1),by rw [Nat.add_sub_of_le hk]; exact bad⟩)
  have hu : mass (A ∩ L) ≤ mass ((P j ∩ remnant K B i v) ∩ cyl h.1) + mass (tailBans B i v (j+1)) :=
    (measureReal_mono sub).trans (measureReal_union_le _ _)
  have high : (1-ρ i/4) * mass (cyl h.1) ≤ mass A := hr.high i v j h hh
  have hpos := mul_pos (ρ_pos i) (show 0 < mass (cyl h.1) by rw [cyl_mass]; positivity)
  linarith only [high,hl,ht,he,hb,hu,hpos]

theorem positive_round (hu : Universal M) (hp : Complete P) (hr : Ready M P T K B) (i : ℕ) :
    ∃ v, reach K i v ∧ IsClosed (remnant K B i v) ∧ 0 < mass (remnant K B i v) ∧
    ∀ Q, ClosedCode Q → 0 < mass (Q ∩ remnant K B i v) → ∀ N : ℕ,
      ∃ x : Word, 0 < mass ((Q ∩ remnant K B i v) ∩ cyl x) ∧
      ∃ n ≥ N, ∀ α ∈ remnant K B i v ∩ cyl x,
        T i v (pref α n) ∧ ¬ charge M i v (pref α n) ∧ α n = false := by
  obtain ⟨v,hv,hm⟩ := positive_budget hr.legal hr.paid hr.one (fun i v j h hh => (hr.shape i v j h hh).1) hu i
  have hc := closed_remnant K B i v
  refine ⟨v,hv,hc,hm,fun Q hQ hq N => ?_⟩
  obtain ⟨D,hD⟩ := density_above ((code_closed hQ).inter hc) hq
    (show 1-ρ i/4 < 1 by linarith [ρ_pos i])
  obtain ⟨j,hj,rfl⟩ := hp.2 Q hQ (max D N)
  have hd : j ≤ depth i v j := by
    have := Nat.le_mul_of_pos_left (j+1) (by omega : 0 < span i+5)
    unfold depth; omega
  obtain ⟨x,hx,ht⟩ := hD (depth i v j) (by omega)
  have hp' : 0 < mass ((P j ∩ remnant K B i v) ∩ cyl x) := by
    apply lt_trans _ ht
    exact mul_pos (by linarith [ρ_le i]) (by rw [cyl_mass]; positivity)
  obtain ⟨α,⟨_,hα⟩,hx'⟩ := nonempty_of_measure_ne_zero (μ := coin)
    (fun hz => hp'.ne' (by rw [mass,Measure.real,hz]; simp))
  have hl : v.1 <+: x := by
    have hle : v.1.length ≤ x.length := by rw [hx,depth]; omega
    exact List.prefix_iff_getElem.mpr ⟨hle,fun k hk =>
      (cyl_iff.mp hα.1.1 k hk).symm.trans (cyl_iff.mp hx' k (hk.trans_le hle))⟩
  obtain ⟨h,hh⟩ := hr.found i v j x hx hl ht.le
  obtain ⟨he,hn⟩ := hr.shape i v j h hh
  refine ⟨h.1,survivors hr i v j h hh,h.2,by omega,fun β hβ => ?_⟩
  obtain ⟨ht,hc⟩ := hr.survived i v j h hh β hβ
  have hz : β ∈ zeros h.2 (span i) := by
    by_contra bad
    exact hβ.1.2 j h hh (by rw [ban_eq]; exact ⟨hβ.2,bad⟩)
  exact ⟨ht,hc,hz _ le_rfl (by unfold span; omega)⟩

#print axioms positive_round
end UniversalPrior.Weak
