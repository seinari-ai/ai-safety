import Universal.Fusion

/-! # Three different tests on one compact convex family
One exposure per comparison works for every subset of the interval. Countably
many exposures suffice exactly for Fσ sets. A strict real price exists exactly
when both the set and its complement are Fσ.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Classical
namespace Universal.Cylinder
variable {S : Set I} {f : Price}

private theorem rim_cont (v : I) : Continuous fun x => rim x v := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_const
  · exact continuous_subtype_val.pow 2

def value (S : Set I) (f : Price) (x v : I) := f (mark S (rim x v)) (rim x v)

def gap (S : Set I) (f : Price) (x : I) := value S f x zero + value S f x one - 2 * value S f x half

private theorem middle (a : Row E) (x : I) :
    2 * a (rim x half) = a (rim x zero) + a (rim x one) := by
  have h : rim x half - rim x zero = (1/2 : ℝ) • (rim x one - rim x zero) := by
    funext i
    fin_cases i <;> simp [rim,zero,one,half]
  have he := congrArg a.linear h
  rw [map_smul,smul_eq_mul,← vsub_eq_sub,← vsub_eq_sub,AffineMap.linearMap_vsub,
    AffineMap.linearMap_vsub,vsub_eq_sub,vsub_eq_sub] at he
  linarith

theorem flat_gap {x : I} (hx : x ∉ S) (f : Price) : gap S f x = 0 := by
  simp only [gap,value,mark_rim,if_neg hx,middle,sub_self]

theorem Weak.gap_pos (h : Weak S f) (x : I)
    (ht : f (mark S (rim x half)) (rim x zero) < value S f x zero) : 0 < gap S f x := by
  have hu := h _ (rim_mem x one) _ (rim_mem x half)
  unfold gap
  apply sub_pos.mpr
  unfold value at *
  rw [middle]
  exact add_lt_add_of_lt_of_le ht hu

private theorem mark_ne {x : I} (hx : x ∈ S) : mark S (rim x zero) ≠ mark S (rim x half) := by
  simp only [mark_rim,if_pos hx]
  intro h
  have : (0:ℝ) = 1/2 := congrFun h 1
  norm_num at this

theorem Strict.gap_pos (h : Strict S f) {x : I} (hx : x ∈ S) : 0 < gap S f x :=
  h.weak.gap_pos x (h _ (rim_mem x zero) _ (rim_mem x half) (mark_ne hx))

/-- Closed bounds on three supporting slopes. The test rows on the left are
fixed; this avoids any continuity assumption on the selected prices. -/
def patch (S : Set I) (f : Price) (n : ℕ) := {x : I | ∀ v ∈ ({zero,one,half} : Set I),
    ∀ z u : I, f (mark S (rim u v)) (rim x v) ≤ value S f z v + n * dist (rim x v) (rim z v)}

theorem patch_closed (S : Set I) (f : Price) (n : ℕ) : IsClosed (patch S f n) := by
  simp only [patch,ofPred_forall]
  refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun z =>
    isClosed_iInter fun u => isClosed_le
      ((f _).continuous_of_finiteDimensional.comp (rim_cont v)) ?_
  exact continuous_const.add (continuous_const.mul ((rim_cont v).dist continuous_const))

theorem Weak.in_patch (h : Weak S f) (x : I) : ∃ n, x ∈ patch S f n := by
  let r (v : I) := f (mark S (rim x v))
  let m (v : I) := ‖LinearMap.toContinuousLinearMap (r v).linear‖
  obtain ⟨n,hn⟩ := exists_nat_ge (max (m zero) (max (m one) (m half)))
  refine ⟨n,fun v hv z u => ?_⟩
  have le : m v ≤ n := by
    rcases hv with rfl | rfl | hv
    · exact (le_max_left _ _).trans hn
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    · obtain rfl : v = half := hv
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have he := (LinearMap.toContinuousLinearMap (r v).linear).le_opNorm (rim x v - rim z v)
  change ‖(r v).linear _‖ ≤ m v * _ at he
  rw [← vsub_eq_sub,AffineMap.linearMap_vsub,vsub_eq_sub,Real.norm_eq_abs] at he
  have ht := he.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  rw [vsub_eq_sub,← dist_eq_norm] at ht
  have ht' := (le_abs_self _).trans ht
  refine (h _ (rim_mem x v) _ (rim_mem u v)).trans ?_
  have hz : r v (rim z v) ≤ value S f z v := h _ (rim_mem z v) _ (rim_mem x v)
  change r v (rim x v) ≤ _
  linarith only [ht',hz]

theorem value_cont (S : Set I) (f : Price) (n : ℕ) {v} (hv : v ∈ ({zero,one,half} : Set I)) :
    ContinuousOn (fun x => value S f x v) (patch S f n) := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (tendsto_iff_dist_tendsto_zero.mp ((rim_cont v).tendsto x)).const_mul (n:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  rw [Real.dist_eq,abs_sub_le_iff]
  have h₁ := hu v hv x u
  have h₂ := hx v hv u x
  rw [dist_comm (rim x v)] at h₂
  unfold value at *
  constructor <;> linarith only [h₁,h₂]

theorem gap_cont (S : Set I) (f : Price) (n : ℕ) : ContinuousOn (gap S f) (patch S f n) :=
  ((value_cont S f n (v := zero) (by simp)).add (value_cont S f n (v := one) (by simp))).sub
    ((value_cont S f n (v := half) (by simp)).const_mul 2)

theorem Weak.pos_sigma (h : Weak S f) : IsSigmaCompact {x | 0 < gap S f x} := by
  let K (n k : ℕ) := {x | x ∈ patch S f n ∧ 1/((k:ℝ)+1) ≤ gap S f x}
  have he : {x | 0 < gap S f x} = ⋃ n, ⋃ k, K n k := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := h.in_patch x
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < gap S f x from hx)
      exact mem_iUnion₂.mpr ⟨n,k,hn,hk.le⟩
    · intro hx
      obtain ⟨n,k,_,hk⟩ := mem_iUnion₂.mp hx
      exact lt_of_lt_of_le (by positivity : 0 < 1/((k:ℝ)+1)) hk
  rw [he]
  exact isSigmaCompact_iUnion _ fun n => isSigmaCompact_iUnion _ fun _ =>
    ((patch_closed S f n).isClosed_le continuousOn_const (gap_cont S f n)).isCompact.isSigmaCompact

theorem Strict.neg_sigma (h : Strict S f) : IsSigmaCompact Sᶜ := by
  let K (n : ℕ) := {x | x ∈ patch S f n ∧ gap S f x = 0}
  have he : Sᶜ = ⋃ n, K n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := h.weak.in_patch x
      exact mem_iUnion.mpr ⟨n,hn,flat_gap hx f⟩
    · intro hx
      obtain ⟨n,_,he⟩ := mem_iUnion.mp hx
      exact fun hx => (h.gap_pos hx).ne' he
  rw [he]
  exact isSigmaCompact_iUnion _ fun n =>
    ((patch_closed S f n).isClosed_eq (gap_cont S f n) continuousOn_const).isCompact.isSigmaCompact

theorem Sequence.pos_sigma (h : Sequence S) : IsSigmaCompact S := by
  obtain ⟨F,hw,hc⟩ := h
  have he : S = ⋃ n, {x | 0 < gap S (F n) x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := hc _ (rim_mem x zero) _ (rim_mem x half) (mark_ne hx)
      exact mem_iUnion.mpr ⟨n,(hw n).gap_pos x hn⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      by_contra he
      exact (flat_gap he (F n)).not_gt hn
  conv => enter [1]; rw [he]
  exact isSigmaCompact_iUnion _ fun n => (hw n).pos_sigma

theorem strict_iff (S : Set I) : (∃ f, Strict S f) ↔ IsSigmaCompact S ∧ IsSigmaCompact Sᶜ := by
  refine ⟨fun ⟨_,h⟩ => ⟨h.seq.pos_sigma,h.neg_sigma⟩,?_⟩
  rintro ⟨h,hc⟩
  obtain ⟨L⟩ := Layers.exists_of_sigma h hc
  exact ⟨_,L.strict⟩

private theorem lift {T : Set I} (ht : T ⊆ S) (hc : IsClosed T) :
    ∃ f, Weak S f ∧ ∀ p ∈ body, ∀ q ∈ body, mark T p ≠ mark T q → f (mark S q) p < f (mark S p) p := by
  obtain ⟨f,hf⟩ := (strict_iff T).mpr ⟨hc.isCompact.isSigmaCompact,open_sigma hc⟩
  refine ⟨f ∘ mark T,fun p hp q hq => ?_,fun p hp q hq ne => ?_⟩
  · simp only [Function.comp_apply,coarsen ht]
    exact hf.weak p hp q hq
  · simp only [Function.comp_apply,coarsen ht]
    exact hf p hp q hq ne

theorem sequence_iff (S : Set I) : Sequence S ↔ IsSigmaCompact S := by
  refine ⟨Sequence.pos_sigma,?_⟩
  rintro ⟨K,hK,he⟩
  choose f hf hg using fun n => lift ((subset_iUnion K n).trans he.le) (hK n).isClosed
  refine ⟨f,hf,fun p hp q hq ne => ?_⟩
  obtain ⟨n,hn⟩ := distinguish he ne
  exact ⟨n,hg n p hp q hq hn⟩

theorem local_price (S : Set I) : LocalPrice (fun p : body => p.val) (fun p => mark S p.val) := by
  intro p q ne
  let K (u : I) : Set I := if u ∈ S then {u} else ∅
  have he : ⋃ u, K u = S := by
    ext u
    rw [mem_iUnion]
    constructor
    · rintro ⟨v,hv⟩; unfold K at hv; split at hv
      · obtain rfl : u = v := hv; assumption
      · exact (notMem_empty _ hv).elim
    · exact fun hu => ⟨u,by unfold K; rw [if_pos hu]; exact mem_singleton _⟩
  obtain ⟨u,hu⟩ := distinguish he ne
  have hc : IsClosed (K u) := by unfold K; split; exact isClosed_singleton; exact isClosed_empty
  obtain ⟨f,hf,hg⟩ := lift ((subset_iUnion K u).trans he.le) hc
  exact ⟨f,fun a b => hf _ a.property _ b.property,hg _ p.property _ q.property hu⟩

end Universal.Cylinder
