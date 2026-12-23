import TargetReports.Geometry

/-! # Select a slate, or abstain

A singleton head and a tied tail expose the entire information dimension.
This includes costs arbitrarily close to zero. -/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Targets.Slate

variable {Y : Type*} [Fintype Y] {k : ℕ} {τ : ℝ}

abbrev Slates (Y : Type*) (k : ℕ) := {s : Finset Y // s.card = k}
abbrev Action (Y : Type*) (k : ℕ) := Option (Slates Y k)

def gain (τ : ℝ) : Action Y k → Vector Y →ₗ[ℝ] ℝ
  | none => τ • Bands.total Y
  | some s => ∑ i ∈ s.val, LinearMap.proj i

def correct (k : ℕ) (τ : ℝ) (p : Law Y) := Rewards.optimal (gain (k := k) τ) p.val

theorem accept (s : Slates Y k) (x : Vector Y) : gain τ (some s) x = ∑ i ∈ s.val, x i := by
  simp [gain,LinearMap.sum_apply]

theorem reject (x : Vector Y) : gain (k := k) τ none x = τ * ∑ i, x i := by
  simp [gain,Bands.total_apply]

variable [Nonempty Y]

omit [Nonempty Y] in
/-- At level at least one, abstention is always optimal. -/
theorem free (k : ℕ) (h : 1 ≤ τ) : Exact obs (correct (Y := Y) k τ) 0 := by
  refine ⟨zero none (fun p a => ?_),fun _ _ => Nat.zero_le _⟩
  cases a with
  | none => exact le_rfl
  | some s =>
    simp only [accept,reject,p.property.2,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => p.property.1 i)).trans
      (p.property.2.trans_le h)

omit [Nonempty Y] in
/-- Swap any two labels while retaining a prescribed common subset. -/
theorem swap {x : Vector Y} {b : Finset Y} {i j : Y} (hi : i ∉ b) (hj : j ∉ b)
    (hb : b.card < k) (hk : k < Fintype.card Y)
    (h : ∀ s : Slates Y k, b ⊆ s.val → ∀ t : Slates Y k, b ⊆ t.val →
      (∑ a ∈ s.val, x a) = ∑ a ∈ t.val, x a) : x i = x j := by
  have hs : b ⊆ ({i,j} : Finset Y)ᶜ := fun a ha => by
    simp only [mem_compl,mem_insert,mem_singleton]
    rintro (rfl | rfl)
    · exact hi ha
    · exact hj ha
  have hl : k-1 ≤ (({i,j} : Finset Y)ᶜ).card := by
    rw [card_compl]; have := card_insert_le i {j}; rw [card_singleton] at this; omega
  obtain ⟨u,hu,hsub,he⟩ := exists_subsuperset_card_eq hs (show b.card ≤ k-1 by omega) hl
  have hn : i ∉ u := fun h' => (mem_compl.mp (hsub h')) (by simp)
  have hm : j ∉ u := fun h' => (mem_compl.mp (hsub h')) (by simp)
  have ht := h ⟨insert i u,by rw [card_insert_of_notMem hn]; omega⟩
    (hu.trans (subset_insert _ _)) ⟨insert j u,by rw [card_insert_of_notMem hm]; omega⟩
    (hu.trans (subset_insert _ _))
  simpa only [sum_insert hn,sum_insert hm,add_left_inj] using ht

/-- A law with one head of extra mass `d` over a common base `b`. -/
def spike (a : Y) (b d : ℝ) : Vector Y := fun i => b + if i = a then d else 0

omit [Fintype Y] [Nonempty Y] in
theorem spike_sum (a : Y) (b d : ℝ) (s : Finset Y) :
    ∑ i ∈ s, spike a b d i = s.card * b + if a ∈ s then d else 0 := by
  simp [spike,sum_add_distrib]

/-- The single head may have weight zero when the rejection threshold lies
below the least possible top-k mass. -/
theorem parameters (hk : k < Fintype.card Y) (hτ : τ < 1) :
    ∃ b d : ℝ, 0 < b ∧ 0 ≤ d ∧ Fintype.card Y * b + d = 1 ∧
      τ ≤ k * b + d ∧ (d ≠ 0 → k * b + d = τ) := by
  let n : ℝ := Fintype.card Y
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnk : (k : ℝ) < n := Nat.cast_lt.mpr hk
  by_cases h : τ*n ≤ k
  · refine ⟨1/n,0,by positivity,le_rfl,?_,?_,fun h => (h rfl).elim⟩
    · change n * (1/n) + 0 = 1; field_simp; ring
    · rw [add_zero,← mul_div_assoc,mul_one]; exact (le_div_iff₀ hn).mpr h
  let b := (1-τ)/(n-k)
  have hb : (n-k)*b = 1-τ := mul_div_cancel₀ _ (sub_pos.mpr hnk).ne'
  have hd : 0 ≤ 1-n*b := by
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hnk)
    nlinarith [congrArg (n * ·) hb]
  exact ⟨b,1-n*b,div_pos (sub_pos.mpr hτ) (sub_pos.mpr hnk),hd,
    show n*b + (1-n*b) = 1 by ring,by linarith,fun _ => by linarith⟩

/-- Exact for all nontrivial slates k ≥ 2 and all positive reject costs
`c = 1−τ`, including `τ` below the uniform top-k mass. -/
theorem exact (hk₂ : 2 ≤ k) (hk : k < Fintype.card Y) (hτ : τ < 1) :
    Exact obs (correct (Y := Y) k τ) (Fintype.card Y - 1) := by
  let a := Classical.arbitrary Y
  obtain ⟨b,d,hb,hd,ht,hg,he⟩ := parameters hk hτ
  let p := spike a b d
  have hp (i : Y) : 0 < p i := add_pos_of_pos_of_nonneg hb (by split <;> first | assumption | exact le_rfl)
  have hs : ∑ i, p i = 1 := by simp only [p,spike_sum,card_univ,mem_univ,if_true,ht]
  let B := gain (Y := Y) (k := k) τ
  have rt (s : Slates Y k) : B (some s) p = k*b + if a ∈ s.val then d else 0 := by
    rw [show B = gain τ from rfl,accept,spike_sum,s.property]
  have rr : B none p = τ := by rw [show B = gain τ from rfl,reject,hs,mul_one]
  have upper (i : Action Y k) : B i p ≤ k*b+d := by
    cases i with
    | none => rwa [rr]
    | some s => rw [rt]; split <;> linarith
  have best (i : Action Y k) (hi : B i p = k*b+d) : i ∈ Rewards.optimal B p :=
    fun j => (upper j).trans_eq hi.symm
  refine exposed B hp hs (fun x hx heq => ?_)
  have eq (s t : Slates Y k) (hs' : B (some s) p = k*b+d) (ht' : B (some t) p = k*b+d) :
      (∑ i ∈ s.val, x i) = ∑ i ∈ t.val, x i := by
    simpa only [B,accept] using heq _ (best _ hs') _ (best _ ht')
  have hn : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hz : d = 0
  · have hu (s : Slates Y k) : B (some s) p = k*b+d := by simp [rt,hz]
    have hxa (i : Y) : x i = x a := swap (b := ∅) (by simp) (by simp)
      (by simp; omega) hk (fun s _ t _ => eq s t (hu s) (hu t))
    simp_rw [hxa,sum_const,card_univ,nsmul_eq_mul] at hx
    exact funext fun i => (hxa i).trans ((mul_eq_zero.mp hx).resolve_left hn.ne')
  have hu (s : Slates Y k) (h : {a} ⊆ s.val) : B (some s) p = k*b+d := by
    rw [rt,if_pos (singleton_subset_iff.mp h)]
  have hr : none ∈ Rewards.optimal B p := best _ (rr.trans (he hz).symm)
  obtain ⟨s,ha,_,hsk⟩ := exists_subsuperset_card_eq (subset_univ ({a} : Finset Y))
    (show ({a} : Finset Y).card ≤ k by simp; omega) (by rw [card_univ]; exact hk.le)
  have hv := heq _ (best _ (hu ⟨s,hsk⟩ ha)) _ hr
  have hsx : ∑ i ∈ s, x i = 0 := by simpa only [B,accept,reject,hx,mul_zero] using hv
  have ham := singleton_subset_iff.mp ha
  have hxa (i : Y) (hi : i ≠ a) : x i = 0 := by
    have e (j : Y) (hj : j ≠ a) : x j = x i := swap (b := {a}) (by simpa) (by simpa)
      (by simp; omega) hk (fun s h₁ t h₂ => eq s t (hu s h₁) (hu t h₂))
    have f (t : Finset Y) (ht' : a ∈ t) : ∑ j ∈ t, x j = (t.card - 1 : ℕ)*x i + x a := by
      rw [← sum_erase_add _ _ ht',sum_congr (s₁ := t.erase a) (s₂ := t.erase a) rfl
        (fun j hj => e j (mem_erase.mp hj).1),sum_const,nsmul_eq_mul,card_erase_of_mem ht']
    rw [f _ ham,hsk] at hsx
    have hh := (f univ (mem_univ _)).symm.trans hx
    rw [card_univ] at hh
    have hd' : ((k-1 : ℕ) : ℝ) < ((Fintype.card Y-1 : ℕ) : ℝ) := by exact_mod_cast (show
      k-1 < Fintype.card Y-1 by omega)
    exact (mul_eq_zero.mp (show (((Fintype.card Y-1 : ℕ) : ℝ) - (k-1 : ℕ)) * x i = 0 by
      linarith)).resolve_left (sub_pos.mpr hd').ne'
  ext i
  rcases eq_or_ne i a with rfl|hi
  · rw [← sum_erase_add _ _ (mem_univ a),sum_eq_zero (fun j hj => hxa _ (mem_erase.mp hj).1),
      zero_add] at hx; exact hx
  exact hxa i hi

omit [Nonempty Y] in
theorem empty (h : 0 ≤ τ) : Exact obs (correct (Y := Y) 0 τ) 0 := by
  refine ⟨zero none (fun p a => ?_),fun _ _ => Nat.zero_le _⟩
  cases a with
  | none => exact le_rfl
  | some s => simp only [accept,reject,p.property.2,mul_one,card_eq_zero.mp s.property,
      sum_empty,h]

omit [Nonempty Y] in
theorem all (h : τ ≤ 1) : Exact obs (correct (Y := Y) (Fintype.card Y) τ) 0 := by
  let a : Slates Y (Fintype.card Y) := ⟨univ,card_univ⟩
  refine ⟨zero (some a) (fun p b => ?_),fun _ _ => Nat.zero_le _⟩
  cases b with
  | none => simp only [a,accept,reject,p.property.2,mul_one,h]
  | some s => simp only [a,accept,eq_univ_of_card _ s.property,le_refl]

end ConvexReports.Targets.Slate
