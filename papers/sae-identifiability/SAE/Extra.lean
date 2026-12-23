import SAE.Recovery

/-! Sharpness of the extra-slot discount on cycles of length at least three.
Recode one whole edge between its singleton and its farthest endpoint. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Law I E) (i : I) (B : ℝ)

def splitEdge : Net (Option I) E where
  U := fun u => Option.elim u (P.D i + B • P.D (P.next i)) P.D
  c := 0
  W := fun u => Option.elim u (B⁻¹ • (P.L (P.next i) + P.L i)) (fun k =>
    if k = i then P.L i - B⁻¹ • P.L (P.next i)
    else if k = P.next i then P.L k - P.L i else P.L k)
  bias u := Option.elim u (-B⁻¹) (fun _ => 0)
  threshold _ := 0
  nn _ := le_rfl

private theorem unchanged (p : 0 < B) (x : E) (u : ⟪P.L i,x⟫_ℝ ≤ 1)
    (ui : 0 ≤ ⟪P.L i,x⟫_ℝ) (vi : 0 ≤ ⟪P.L (P.next i),x⟫_ℝ)
    (v : ⟪P.L (P.next i),x⟫_ℝ ≤ 1) (h : ⟪P.L i,x⟫_ℝ = 0 ∨ ⟪P.L (P.next i),x⟫_ℝ = 0) :
    (splitEdge P i B).cost low x = (pad (bench P 0 0 le_rfl)).cost low x := by
  have hz : (splitEdge P i B).z x = (pad (bench P 0 0 le_rfl)).z x := by
    ext k; cases k with
    | none =>
      have f : ⟪P.L (P.next i),x⟫_ℝ + ⟪P.L i,x⟫_ℝ ≤ 1 := by rcases h with a|a <;> linarith
      have t := mul_le_mul_of_nonneg_left f (inv_pos.mpr p).le
      simp only [Net.z,splitEdge,pad,Option.elim,real_inner_smul_left,inner_add_left,inner_zero_left,add_zero,jump]
      rw [if_neg (by linarith),if_neg (lt_irrefl _)]
    | some k =>
      simp only [Net.z,splitEdge,Option.elim,pad,bench,add_zero]
      by_cases e : k = i
      · subst k; rw [if_pos rfl,inner_sub_left,real_inner_smul_left]
        rcases h with a|a
        · rw [a,zero_sub]; unfold jump; split_ifs <;> nlinarith [inv_pos.mpr p]
        · rw [a,mul_zero,sub_zero]
      rw [if_neg e]; by_cases f : k = P.next i
      · subst k; rw [if_pos rfl,inner_sub_left]
        rcases h with a|a
        · rw [a,sub_zero]
        · rw [a,zero_sub]; unfold jump; split_ifs <;> linarith
      rw [if_neg f]
  have hn : (pad (bench P 0 0 le_rfl)).z x none = 0 := by simp [Net.z,pad,Option.elim,jump]
  simp only [Net.cost,Net.n,Net.err,Net.out,hz,decode,Fintype.sum_option,hn,zero_smul,zero_add]
  simp [pad,bench,splitEdge,Option.elim]

private theorem move (p : 0 < B) (r : R) (m : P.b i (some r) ≤ B) :
    let x := P.y (i,r)
    let G := splitEdge P i B
    G.cost low x ≤ 2*low ∧ (P.b i (some r) = B → G.cost low x = low) := by
  let a := (i,some r)
  let x := P.x a
  let b := P.b i (some r)
  let G := splitEdge P i B
  have d : ⟪P.L i,x⟫_ℝ = 1 := P.main a
  have g : ⟪P.L (P.next i),x⟫_ℝ = b := P.minor a
  have u : 0 < b := by unfold b; linarith [(P.range i r).1]
  have l : b < 1 := by unfold b; linarith [(P.range i r).2]
  have hi : B⁻¹ * b ≤ 1 := by rw [inv_mul_le_iff₀ p, mul_one]; exact m
  have hp := mul_pos (inv_pos.mpr p) u
  have noneZ : G.z x none = B⁻¹*b := by
    simp only [Net.z,G,splitEdge,Option.elim,real_inner_smul_left,inner_add_left,g,d,jump]
    rw [if_pos (by linarith)]; ring
  have iZ : G.z x (some i) = 1 - B⁻¹*b := by
    simp only [Net.z,G,splitEdge,Option.elim,ite_true,add_zero,inner_sub_left,d,g,real_inner_smul_left,jump]
    split <;> linarith
  have other (k) (hk : k ≠ i) : G.z x (some k) = 0 := by
    simp only [Net.z,G,splitEdge,Option.elim,if_neg hk,add_zero]
    by_cases e : k = P.next i
    · subst k; rw [if_pos rfl,inner_sub_left,d,g,jump,if_neg (by linarith)]
    · have z : ⟪P.L k,x⟫_ℝ = 0 := P.miss a k hk e
      rw [if_neg e,z,jump,if_neg (lt_irrefl _)]
  have decodeEq : G.out x = x := by
    rw [Net.out,decode,Fintype.sum_option,noneZ,sum_eq_single i,iZ]
    · change (B⁻¹*b) • (P.D i + B • P.D (P.next i)) + (1-B⁻¹*b) • P.D i = P.D i + b • P.D (P.next i)
      rw [smul_add,smul_smul,show B⁻¹*b*B = b by field_simp]; module
    · intro k _ hk; rw [other k hk,zero_smul]
    · simp
  have sub : support (G.z x) ⊆ {none,some i} := by
    rintro (_|k) h
    · simp
    · by_cases t : k = i
      · simp [t]
      · exact (mem_support.mp h (other k t)).elim
  change G.cost low x ≤ _ ∧ (b = B → G.cost low x = _)
  have cost : G.cost low x = low * (support (G.z x)).card := by
    rw [Net.cost,Net.err,decodeEq,show G.c = 0 from rfl,sub_zero,sub_self,energy_zero,zero_add]; rfl
  rw [cost]; constructor
  · have s : ((support (G.z x)).card:ℝ) ≤ 2 := by exact_mod_cast (card_le_card sub).trans (by simp : ({none,some i} : Finset (Option I)).card ≤ 2)
    linarith only [mul_le_mul_of_nonneg_left s lowPos.le]
  · intro eq
    have s : support (G.z x) = {none} := by
      ext k; cases k with
      | none => simp [noneZ,hp.ne']
      | some k =>
        by_cases hk : k = i
        · subst k; simp [iZ,eq,p.ne']
        · simp [other k hk]
    simp [s]

theorem extraExact (cycle : P.next (P.next i) ≠ i) :
    ∃ G : Net (Option I) E, risk P G low = risk P (bench P 0 0 le_rfl) low - low ∧
      ∀ V : Net (Option I) E, risk P G low ≤ risk P V low := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun r : R => P.b i (some r)) univ_nonempty
  let B := P.b i (some r)
  let G := splitEdge P i B
  let A := bench P 0 0 le_rfl
  have p : 0 < B := by unfold B; linarith [(P.range i r).1]
  have same (a : Row I) (h : ⟪P.L i,P.x a⟫_ℝ = 0 ∨ ⟪P.L (P.next i),P.x a⟫_ℝ = 0) :
      G.cost low (P.x a) = A.cost low (P.x a) := by
    have u (k : I) : 0 ≤ ⟪P.L k,P.x a⟫_ℝ ∧ ⟪P.L k,P.x a⟫_ℝ ≤ 1 := by
      by_cases e : k = a.1
      · rw [e,P.main]; norm_num
      by_cases f : k = P.next a.1
      · rw [f,P.minor]; exact ⟨(P.bound ..).1,by linarith [(P.bound a.1 a.2).2]⟩
      rw [P.miss _ _ e f]; norm_num
    rw [show G = splitEdge P i B from rfl,unchanged P i B p _ (u _).2 (u _).1 (u _).1 (u _).2 h,padCost]
  have orig : G.cost low 0 = A.cost low 0 := by
    unfold G; rw [unchanged P i B p 0 (by simp) (by simp) (by simp) (by simp) (by simp),padCost]
  have an (k : I) : G.cost low (P.D k) = A.cost low (P.D k) := by
    rw [← P.anchor k]; apply same; rw [P.anchor]
    by_cases e : i = k
    · subst k; exact .inr (P.off _ _ (P.diff i))
    exact .inl (P.off _ _ e)
  obtain ⟨H⟩ := matchNear P A (by unfold A; rw [planted]; unfold low; linarith)
  have edge (e : Edge I) : G.cost low (P.y e) + (if e = (i,r) then low else 0) ≤ A.cost low (P.y e) := by
    obtain ⟨k,s⟩ := e
    by_cases q : k = i
    · subst k; have m := move P i B p s (hr s (mem_univ s))
      by_cases eq : s = r
      · subst s; rw [if_pos rfl]; unfold G
        rw [m.2 rfl]; linarith only [H.edge (i,r)]
      rw [if_neg (by simp [eq]),add_zero]; exact m.1.trans (H.edge _)
    rw [if_neg (by simp [q]),add_zero]; apply le_of_eq; apply same (k,some s)
    by_cases f : k = P.next i
    · subst k; exact .inl (P.miss _ _ (P.diff _).symm cycle.symm)
    · exact .inr (P.miss _ _ (Ne.symm f) (Ne.symm (P.next.injective.ne q)))
  have s := sum_le_sum (s:=univ) (fun e _ => edge e)
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at s
  have eq : risk P G low = risk P A low - low := by
    apply le_antisymm _ (extra P G)
    rw [risk,risk,expand,expand,orig]; simp only [an]; linarith only [s]
  exact ⟨G,eq,fun V => eq.trans_le (extra P V)⟩
end SAE.Graph
