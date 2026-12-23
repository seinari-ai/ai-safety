import CircuitAudit.Geometry

/-! Near paired capacity, enumerate by *slack*, irrespective of ambient nuisance rank.
 One ordinary matroid intersection per generated flat replaces all its cuts. -/
namespace CircuitAudit.DefectFamily
open Finset Classical
noncomputable section
variable {C : CircuitClass} (B : DefectFamily C)

def closure (T : Finset C.X) := univ.filter fun x => B.K ⊓ C.hidden T ≤ C.hidden {x}

theorem closure_test (T : Finset C.X) (x : C.X) :
    x ∈ B.closure T ↔ B.nuisance (insert x T) = B.nuisance T := by
  have eq : C.hidden (insert x T) = C.hidden T ⊓ C.hidden {x} := by
    ext v; simp [C.mem_hidden,and_comm]
  simp only [closure,mem_filter,mem_univ,true_and,nuisance,eq,loss_chain,Nat.add_eq_left,loss_zero]

theorem closure_contains (T : Finset C.X) : T ⊆ B.closure T := by
  intro x hx; rw [closure_test,insert_eq_of_mem hx]

theorem closure_space (T : Finset C.X) : B.K ⊓ C.hidden (B.closure T) = B.K ⊓ C.hidden T := by
  refine le_antisymm (inf_le_inf_left _ (C.hidden_anti (B.closure_contains T))) ?_
  intro v hv
  refine ⟨hv.1,C.mem_hidden.mpr fun x hx => ?_⟩
  exact C.mem_hidden.mp ((mem_filter.mp hx).2 hv) x (mem_singleton_self _)

theorem closure_flat (T : Finset C.X) : B.Flat (B.closure T) := by
  intro x h
  rw [← closure_test] at h
  have le := (mem_filter.mp h).2
  rw [B.closure_space] at le
  exact mem_filter.mpr ⟨mem_univ _,le⟩

/-- A witness can be generated from the contracted set using one site per
 strictly positive rank increment. A two-row increment still costs one site. -/
theorem generators (H T : Finset C.X) : ∃ S ⊆ T,
    S.card + B.nuisance H ≤ B.nuisance (H ∪ T) ∧ H ∪ T ⊆ B.closure (H ∪ S) := by
  let good := T.powerset.filter fun S => S.card + B.nuisance H ≤ B.nuisance (H ∪ S)
  obtain ⟨S,hs,maximal⟩ := good.exists_max_image Finset.card ⟨∅,by simp [good]⟩
  obtain ⟨sub,price⟩ := mem_filter.mp hs
  have st := mem_powerset.mp sub
  refine ⟨S,st,price.trans (B.nuisance_mono (union_subset_union (Subset.refl H) st)),
    union_subset (subset_union_left.trans (B.closure_contains _)) ?_⟩
  intro x hx
  by_contra bad
  have ne : x ∉ S := fun h => bad (B.closure_contains _ (mem_union_right H h))
  rw [closure_test] at bad
  have le := B.nuisance_mono (subset_insert x (H ∪ S))
  have hc := card_insert_of_notMem ne
  have := maximal (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx st),by
    rw [show H ∪ insert x S = insert x (H ∪ S) by ext; simp]; omega⟩)
  omega

def width (H : Finset C.X) (p q : ℕ) := min p (min (B.nuisance univ - B.nuisance H)
    (2*p + q - B.risk (C.hidden H)))

def Fits (H F : Finset C.X) (p q : ℕ) :=
  let a := (rowRank C.a).afterSet H
  let b := (rowRank C.b).afterSet H
  let g := B.risk ⊤ + B.nuisance F - (q + loss ⊤ (C.hidden H))
  let k := g-p
  g ≤ 2*p ∧ g ≤ a.r F + b.r F ∧ ∃ I ⊆ F, I.card = k ∧ a.r I = k ∧ b.r I = k

private theorem fit_iff (H F : Finset C.X) (p q : ℕ) : B.Fits H F p q ↔
    ∃ T ⊆ F, T.card ≤ p ∧ B.risk ⊤ + B.nuisance F - (q + loss ⊤ (C.hidden H)) ≤
      ((rowRank C.a).afterSet H).r T + ((rowRank C.b).afterSet H).r T := by
  rw [Rank.paired_sampling]
  unfold Fits
  dsimp only
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨I,hI,hc,ha,hb⟩ U _
    have := ((rowRank C.a).afterSet H).split_bound ((rowRank C.b).afterSet H) hI U
    omega
  · exact fun h => Rank.intersection _ _ _ _ fun U hu => by have := h U hu; omega

/-- Enumerate at most sum_{i=0}^width binomial(|X|,i) seeds, even when
 there are exponentially many flats. No search over partitions inside `Fits`. -/
theorem slack_synthesis (H : Finset C.X) (p q : ℕ) : B.Cuts H p q ↔
    ∃ S : Finset C.X, S.card ≤ B.width H p q ∧ B.Fits H (B.closure (H ∪ S)) p q := by
  constructor
  · intro h
    obtain ⟨T,ht,hr⟩ := (B.cuts_iff _ _ _).mp h
    obtain ⟨S,st,price,cover⟩ := B.generators H T
    have ac := B.accounting (H ∪ T)
    have ac0 := B.accounting H
    have a := ((rowRank C.a).afterSet H).card_bound T
    have b := ((rowRank C.b).afterSet H).card_bound T
    simp only [Rank.afterSet] at a b
    have ma := (rowRank C.a).mono (show H ⊆ H ∪ T from subset_union_left)
    have mb := (rowRank C.b).mono (show H ⊆ H ∪ T from subset_union_left)
    refine ⟨S,?_,(B.fit_iff _ _ _ _).mpr ⟨T,subset_union_right.trans cover,ht,?_⟩⟩
    · have := B.nuisance_mono (subset_univ (H ∪ T))
      have := card_le_card st
      unfold width; omega
    · have le : B.nuisance (B.closure (H ∪ S)) ≤ B.nuisance (H ∪ T) := by
        have he : B.nuisance (B.closure (H ∪ S)) = B.nuisance (H ∪ S) := by
          unfold nuisance loss; rw [closure_space]
        exact he.le.trans (B.nuisance_mono (union_subset_union (Subset.refl H) st))
      simp only [Rank.afterSet,C.trace_rank]; omega
  · rintro ⟨S,_,fit⟩
    exact ⟨_,B.closure_flat _,subset_union_left.trans (B.closure_contains _),
      (Rank.paired_sampling ..).mp ((B.fit_iff _ _ _ _).mp fit)⟩
end
end CircuitAudit.DefectFamily
