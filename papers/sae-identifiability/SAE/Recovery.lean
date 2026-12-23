import SAE.Offset
import SAE.Failure

/-! Matched-width rigidity, and the maximum gain from one extra slot. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Law I E) (F : Net I E)

theorem minimum : risk P (bench P 0 0 le_rfl) low ≤ risk P F low := by
  rw [planted]; rcases floor P F (by omega) with h|h <;> unfold low at * <;> linarith

theorem extra (G : Net (Option I) E) :
    risk P (bench P 0 0 le_rfl) low - low ≤ risk P G low := by
  rw [planted]; rcases floor P G (by simp) with h|h
  · rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at h; linarith
  · unfold low at *; linarith

structure Matching (P : Law I E) (F : Net I E) where
  e : Equiv.Perm I
  origin : F.n 0 = 0
  one : ∀ i, support (F.z (P.D i)) = {e i}
  pos : ∀ i, 0 < F.z (P.D i) (e i)
  edge : ∀ b : Edge I, 2*low ≤ F.cost low (P.y b)

private theorem each {A : Type*} [Fintype A] (f : A → ℝ) {d u : ℝ}
    (h : ∀ a, d ≤ f a) (s : (∑ a, f a) ≤ Fintype.card A * d + u) (a : A) : f a ≤ d + u := by
  have v := single_le_sum (s:=univ) (f:=fun i => f i - d) (fun i _ => sub_nonneg.mpr (h i)) (mem_univ a)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at v; linarith

theorem matchNear (fit : risk P F low ≤ 130 * Fintype.card I * low + low/2) :
    Nonempty (Matching P F) := by
  classical
  obtain ⟨hn,c,r⟩ := pin P F (by omega) fit
  have nn := mul_nonneg (show (0:ℝ) ≤ 32*Fintype.card I by positivity) (F.price lowPos.le 0)
  rw [risk,total] at fit
  have bound := each (fun i => F.cost low (P.D i)) (d:=low) (u:=low/2)
    (fun i => by simpa using minPrice P F c (i,none)) (by unfold low at *; linarith only [fit,nn,r])
  have ca (i : I) : Cheap P F (i,none) := by unfold Cheap; rw [P.anchor]; unfold low at *; linarith [bound i]
  have na (i : I) : F.n (P.D i) = 1 := by
    simpa using regularHot P F (w:=i) (.inl c) (ca i)
  choose p s u w using fun i => F.hot (na i)
  have unique (a : Row I) (ha : Cheap P F a) (i : I) (hu : 0 < F.z (P.x a) (p i))
      (hw : F.out (P.x a) = F.z (P.x a) (p i) • F.U (p i)) : a = (i,none) := by
    rcases le_total (F.z (P.x a) (p i)) (F.z (P.D i) (p i)) with le|le
    · apply distinct P F (w:=i) (.inl c) (.inl c) ha (ca i) (div_nonneg hu.le (u i).le)
        ((div_le_one (u i)).mpr le)
      rw [P.anchor,hw,w i,smul_smul,div_mul_cancel₀ _ (u i).ne']
    · symm
      apply distinct P F (w:=i) (.inl c) (.inl c) (ca i) ha (div_nonneg (u i).le hu.le)
        ((div_le_one hu).mpr le)
      rw [P.anchor,hw,w i,smul_smul,div_mul_cancel₀ _ hu.ne']
  have hi : Function.Injective p := by
    intro i j eq
    have e := unique (i,none) (ca i) j (by rw [P.anchor,← eq]; exact u i)
      (by rw [P.anchor,← eq]; exact w i)
    exact congrArg Prod.fst e
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,rfl⟩)
  refine ⟨⟨e,hn,s,u,?_⟩⟩
  intro b; by_contra! h
  let a := (b.1,some b.2)
  have ch : Cheap P F a := h
  obtain ⟨v,_,hv,wv⟩ := F.hot (regularHot P F (w:=b.1) (.inl c) ch)
  obtain ⟨i,eq⟩ := e.surjective v
  change p i = v at eq; subst v
  have bad := congrArg Prod.snd (unique a ch i hv wv)
  simp [a] at bad

/-- The remaining excess bounds each distortion, even before proving that
joint codes contain both intended slots. -/
theorem Matching.errors {d : ℝ} (H : Matching P F)
    (fit : risk P F low ≤ 130 * Fintype.card I * low + d) :
    32 * Fintype.card I * energy F.c ≤ d ∧ (∀ i, F.err (P.D i) ≤ d/2) ∧
    (∀ e, F.cost low (P.y e) ≤ 2*low + d) := by
  have an (i : I) : F.cost low (P.D i) = F.err (P.D i) + low := by simp [Net.cost,Net.n,H.one]
  have on : F.cost low 0 = energy F.c := by
    rw [Net.cost,Net.err,F.blank H.origin,H.origin]; simp [energy]
  rw [risk,expand,on] at fit
  simp only [an,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at fit
  have a := sum_nonneg (s:=univ) (fun i _ => F.nonneg (P.D i))
  have o := mul_nonneg (show (0:ℝ) ≤ 32*Fintype.card I by positivity) (energy_nn F.c)
  have j := sum_le_sum (s:=univ) (fun e _ => H.edge e)
  simp only [sum_const,card_univ,nsmul_eq_mul,Edge,Fintype.card_prod,R,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] at j
  refine ⟨by linarith only [fit,j,a],?_,?_⟩
  · intro i
    have b := single_le_sum (s:=univ) (fun k _ => F.nonneg (P.D k)) (mem_univ i)
    linarith only [fit,o,b,j]
  · apply each _ H.edge
    simp only [Edge,Fintype.card_prod,R,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [fit,o,a]


def Recovers : Prop := F.c = 0 ∧ ∃ H : Matching P F,
    (∀ i, F.z (P.D i) (H.e i) • F.U (H.e i) = P.D i) ∧
    ∀ a : Row I, ∀ i, F.z (P.x a) (H.e i) = ⟪P.L i,P.x a⟫_ℝ * F.z (P.D i) (H.e i)

theorem recovery (fit : risk P F low ≤ risk P (bench P 0 0 le_rfl) low) : Recovers P F := by
  classical
  rw [planted] at fit
  obtain ⟨H⟩ := matchNear P F (by unfold low at *; linarith)
  obtain ⟨oc,an,je⟩ := Matching.errors P F H (d:=0) (by rw [add_zero]; exact fit)
  have hc : F.c = 0 := by
    rw [← energy_eq_zero]; apply le_antisymm _ (energy_nn _)
    exact nonpos_of_mul_nonpos_right oc (by linarith [P.m])
  have ha (i : I) : F.z (P.D i) (H.e i) • F.U (H.e i) = P.D i := by
    have h := an i
    rw [Net.err, hc, sub_zero, Net.out, decode_single _ (H.one i),zero_div] at h
    exact (sub_eq_zero.mp (energy_eq_zero.mp (le_antisymm h (energy_nn _)))).symm
  have read (x : E) (i : I) : ⟪P.L i,F.out x⟫_ℝ * F.z (P.D i) (H.e i) = F.z x (H.e i) := by
    rw [Net.out,decode,← Equiv.sum_comp H.e (fun j => F.z x j • F.U j),inner_sum,sum_mul]
    rw [sum_eq_single i]
    · have h := congrArg (fun u => ⟪P.L i,u⟫_ℝ) (ha i)
      simp only [real_inner_smul_right,P.diag] at h
      rw [real_inner_smul_right]; rw [mul_assoc, mul_comm ⟪P.L i,F.U (H.e i)⟫_ℝ, h, mul_one]
    · intro j _ ne
      have h := congrArg (fun u => ⟪P.L i,u⟫_ℝ) (ha j)
      simp only [real_inner_smul_right,P.off _ _ ne.symm] at h
      rw [real_inner_smul_right,(mul_eq_zero.mp h).resolve_left (H.pos j).ne']; ring
    · simp
  refine ⟨hc,H,ha,?_⟩
  rintro ⟨k,_|b⟩ i
  · rw [P.anchor]; by_cases e : i = k
    · subst i; simp [P.diag]
    · have hn : H.e i ∉ support (F.z (P.D k)) := by simp [H.one,e]
      simpa [P.off _ _ e] using hn
  · let y := P.y (k,b)
    have v := je (k,b)
    have n : 2 ≤ F.n y := by
      by_contra! bad
      have nn : (F.n y:ℝ) ≤ 1 := by exact_mod_cast (show F.n y ≤ 1 by omega)
      have u : F.err y ≤ 2*low := by
        change F.cost low y ≤ _ at v; unfold Net.cost at v
        linarith only [v,mul_nonneg lowPos.le (Nat.cast_nonneg (α:=ℝ) (F.n y))]
      have active (j : I) (hj : 99/1000 ≤ ⟪P.L j,y⟫_ℝ) : H.e j ∈ support (F.z y) := by
        rw [mem_support, ← read]
        apply mul_ne_zero _ (H.pos j).ne'; intro z
        have r := F.readErr P y j
        rw [z,hc,inner_zero_right,sub_zero,sub_zero] at r
        unfold low at u; nlinarith only [r,hj,u]
      have s : ({H.e k,H.e (P.next k)} : Finset I) ⊆ support (F.z y) := by
        rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨active k (by unfold y Law.y; rw [P.main (k,some b)]; norm_num),
          active (P.next k) (by unfold y Law.y; rw [P.minor (k,some b)]; exact (P.range k b).1)⟩
      have h := card_le_card s
      rw [card_pair (H.e.injective.ne (P.diff k).symm)] at h; exact bad.not_ge h
    have err : F.err y ≤ 0 := by
      change F.cost low y ≤ _ at v; unfold Net.cost at v
      have q : (2:ℝ) ≤ F.n y := by exact_mod_cast n
      linarith only [v,mul_le_mul_of_nonneg_left q lowPos.le]
    have eq := energy_eq_zero.mp (le_antisymm err (F.nonneg y))
    rw [hc,sub_zero,sub_eq_zero] at eq
    change F.z y _ = ⟪_, y⟫_ℝ * _
    exact (read y i).symm.trans (by rw [← eq])

/-- One extra row, identically silent on the whole ambient space. -/
def pad : Net (Option I) E where
  U := fun j => Option.elim j 0 F.U
  c := F.c
  W := fun j => Option.elim j 0 F.W
  bias := fun j => Option.elim j 0 F.bias
  threshold := fun j => Option.elim j 0 F.threshold
  nn j := by cases j with
             | none => exact le_rfl
             | some i => exact F.nn i

theorem padCost (l : ℝ) : (pad F).cost l = F.cost l := by
  classical
  apply funext; intro x
  have hz : (pad F).z x none = 0 := by simp [pad,Net.z,Option.elim,jump]
  have hs : support ((pad F).z x) = (support (F.z x)).image some := by
    ext k; cases k with
    | none => simp [hz]
    | some i => simp; rfl
  rw [Net.cost,Net.n,hs,card_image_of_injective _ (Option.some_injective I), Net.err,
    Net.out,decode,Fintype.sum_option,hz,zero_smul,zero_add]; rfl

theorem padRisk (l : ℝ) : risk P (pad F) l = risk P F l := by
  rw [risk,risk,padCost]

theorem extraFailure (G : Net (Option I) E)
    (near : ∀ V : Net (Option I) E, risk P G high ≤ risk P V high + Fintype.card I / 1000) :
    ∃ T : Finset (Edge I), 78 * Fintype.card (Edge I) ≤ 100 * T.card ∧ ∀ e ∈ T, Hits P G e := by
  apply failure; rw [← padRisk]; exact near _
end SAE.Graph
