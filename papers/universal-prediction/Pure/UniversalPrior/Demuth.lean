import Pure.UniversalPrior.SchnorrFusion

/-! Allow arbitrary limit-computable selections of c.e. open components.
This includes every Demuth test: a computable bound on the number of
index changes is unnecessary. We avoid a whole tail, not one component. -/
namespace UniversalPrior.Weak
open MeasureTheory Primrec Atomless Oracle Filter

namespace Relative
variable (ν : Measure Path) [IsProbabilityMeasure ν]

structure LimitTest (U : ℕ → Set Path) : Prop where
  indices : ∃ (A : ℕ → Word → Prop) (f : ℕ → ℕ), REPred (fun z : ℕ × Word => A z.1 z.2) ∧
    Computes f ∧ ∀ n, U n = opens (A (f n))
  bound : ∀ n, ν.real (U n) ≤ 1/(2:ℝ)^n

def PassLimits (α : Path) := ∀ U, LimitTest ν U → ∀ᶠ n in atTop, α ∉ U n

omit [IsProbabilityMeasure ν] in
/-- A computable approximation to component indices, changing finitely
many times in each row, suffices. This includes computably bounded changes. -/
theorem PassLimits.staged {α} (h : PassLimits ν α) {A : ℕ → Word → Prop} {a : ℕ × ℕ → ℕ}
    {U : ℕ → Set Path} (he : REPred (fun z : ℕ × Word => A z.1 z.2)) (ha : Computable a)
    (hf : ∀ n, {s | a (n,s) ≠ a (n,s+1)}.Finite)
    (hu : ∀ n, ∀ᶠ s in atTop, U n = opens (A (a (n,s))))
    (hb : ∀ n, ν.real (U n) ≤ 1/(2:ℝ)^n) : ∀ᶠ n in atTop, α ∉ U n := by
  have ex (n) : ∃ i, ∀ᶠ s in atTop, a (n,s) = i := by
    obtain ⟨t,ht⟩ := (hf n).bddAbove
    refine ⟨a (n,t+1),eventually_atTop.mpr ⟨t+1,fun s hs => ?_⟩⟩
    induction s,hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      have he : a (n,s) = a (n,s+1) := Classical.byContradiction fun e => (not_le.mpr hs) (ht e)
      exact he.symm.trans ih
  choose f stable using ex
  refine h U ⟨⟨A,f,he,of_computable_limit ha stable,fun n => ?_⟩,hb⟩
  obtain ⟨s,hs,eq⟩ := ((hu n).and (stable n)).exists
  rwa [eq] at hs

omit [IsProbabilityMeasure ν] in
theorem limits_countable : Set.Countable {U | LimitTest ν U} := by
  obtain ⟨V,_,hv⟩ := enumerate (ℕ × Word)
  obtain ⟨G,_,hg⟩ := enumerate (ℕ × Word × ℕ)
  let tests (p : ℕ × ℕ) (n : ℕ) : Set Path :=
    {α | ∃ i, Answer (G p.2) n i ∧ α ∈ opens (fun x => V p.1 (i,x))}
  apply (Set.countable_range tests).mono
  intro U h
  obtain ⟨A,f,ha,⟨g,he,ef⟩,hu⟩ := LimitTest.indices h
  obtain ⟨i,_,hi⟩ := hv _ ha 0
  obtain ⟨j,_,hj⟩ := hg _ he 0
  refine ⟨(i,j),?_⟩
  ext n α
  simp [tests,hi,hj,ef,hu]

def late (U : ℕ → Set Path) (m : ℕ) := ⋃ j, U (m+1+j)

theorem LimitTest.late_bound {U} (h : LimitTest ν U) (m : ℕ) : ν.real (late U m) ≤ 1/(2:ℝ)^m := by
  let c := 1/(2:ℝ)^(m+1)
  have hs : HasSum (fun j : ℕ => c * (1/2:ℝ)^j) (1/(2:ℝ)^m) := by
    rw [show 1/(2:ℝ)^m = c * (1-1/2)⁻¹ by unfold c; rw [pow_succ]; ring]
    exact (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left c
  refine union_of_hasSum ν hs fun j => (h.bound _).trans_eq ?_
  rw [pow_add,div_pow,one_pow]; unfold c; ring

private def merged (A : ℕ → Word → Prop) (L : List ℕ) (x : Word) := ∃ i ∈ L, A i x

private theorem re_merged {A : ℕ → Word → Prop} (ha : REPred (fun z : ℕ × Word => A z.1 z.2)) :
    REPred (fun z : List ℕ × Word => merged A z.1 z.2) := by
  have mem : PrimrecRel (fun x : ℕ => fun l : List ℕ => x ∈ l) :=
    (Primrec.eq.exists_mem_list.comp snd fst).of_eq (by simp)
  exact re_ex (re_and (re_prim (mem.comp snd (fst.comp fst))) (re_pull ha (snd.pair (snd.comp fst))))

private def front (f : ℕ → ℕ) (m n : ℕ) := (List.range (n+1)).map fun j => f (m+1+j)

private theorem front_comp {f : ℕ → ℕ} (hf : Computes f) (m : ℕ) {q : List ℕ × ℕ → List Word}
    (hq : Computes q) : Computes (fun n => q (front f m n,2*n+1)) := by
  obtain ⟨a,ha,ea⟩ := computes_iff.mp hf
  obtain ⟨b,hb,eb⟩ := computes_iff.mp hq
  let l := fun z : ℕ × ℕ => front (fun i => a (i,z.2)) m z.1
  have hl : Primrec l := list_map (g := fun (z : ℕ × ℕ) j => a (m+1+j,z.2))
    (list_range.comp (succ.comp fst)) (ha.comp ((nat_add.comp (const (m+1)) snd).pair (snd.comp fst)))
  refine computes_iff.mpr ⟨_,hb.comp ((hl.pair (succ.comp (nat_mul.comp (const 2) fst))).pair snd),fun n => ?_⟩
  have hs : ∀ᶠ s in atTop, ∀ j ∈ Finset.range (n+1), a (m+1+j,s) = f (m+1+j) :=
    (eventually_all_finset _).mpr fun j _ => ea _
  filter_upwards [hs,eb (front f m n,2*n+1)] with s hs he
  have eq : l (n,s) = front f m n := by
    exact List.map_congr_left fun j hj => hs j (by simpa using hj)
  rw [eq]; exact he

private theorem front_iff {U : ℕ → Set Path} {A : ℕ → Word → Prop} {f : ℕ → ℕ}
    (h : ∀ n, U n = opens (A (f n))) {α : Path} {m n : ℕ} :
    α ∈ opens (merged A (front f m n)) ↔ ∃ j < n+1, α ∈ U (m+1+j) := by
  constructor
  · rintro ⟨x,⟨i,hi,hx⟩,hc⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,List.mem_range.mp hj,by rw [h]; exact ⟨x,hx,hc⟩⟩
  · rintro ⟨j,hj,hc⟩; rw [h] at hc
    obtain ⟨x,hx,hc⟩ := hc
    exact ⟨x,⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,hx⟩,hc⟩


theorem LimitTest.tail_closed (eff : LowerOpens ν) {U} (h : LimitTest ν U) (m : ℕ) : KClosed ν (late U m)ᶜ := by
  obtain ⟨A,f,ha,hf,e⟩ := h.indices
  obtain ⟨q,hq,eq⟩ := closed_requests ν eff (re_merged ha)
  refine ⟨?_,_,front_comp hf m hq,fun n => ?_⟩
  · unfold late; rw [Set.compl_iUnion]
    refine isClosed_iInter fun j => ?_
    rw [e]; exact code_closed ⟨_,re_pull (P := fun z : ℕ × Word => A z.1 z.2)
      (f := fun x : Word => (f (m+1+j),x)) ha ((const _).pair .id),rfl⟩
  · let W := opens (merged A (front f m n))
    let C := closedList (q (front f m n,2*n+1))
    obtain ⟨hsub,herr⟩ := eq (front f m n) (2*n+1)
    have hle : W ⊆ late U m := by
      intro α hα
      obtain ⟨j,_,hj⟩ := (front_iff e).mp hα
      exact Set.mem_iUnion.mpr ⟨j,hj⟩
    have h0 : (late U m)ᶜ \ C = ∅ := Set.sdiff_eq_empty.mpr ((Set.compl_subset_compl.mpr hle).trans hsub)
    have h1 : C \ (late U m)ᶜ ⊆ (C \ Wᶜ) ∪ late U (m+(n+1)) := by
      rintro α ⟨hc,hu⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show α ∈ late U m from not_not.mp hu)
      by_cases hj' : j < n+1
      · exact .inl ⟨hc,not_not.mpr ((front_iff e).mpr ⟨j,hj',hj⟩)⟩
      · exact .inr (Set.mem_iUnion.mpr ⟨j-(n+1),by rwa [show m+(n+1)+1+(j-(n+1)) = m+1+j by omega]⟩)
    change ν.real ((late U m)ᶜ \ C) + ν.real (C \ (late U m)ᶜ) ≤ _
    rw [h0,show ν.real ∅ = 0 by simp [Measure.real],zero_add]
    apply le_trans (measureReal_mono h1)
    have pow : (↑(2*n+1:ℕ) : ℝ) + 1 ≤ 2^(m+(n+1)) := by
      have p : (n:ℝ)+1 ≤ (2:ℝ)^n := by
        simpa [add_comm,show (1:ℝ)+1 = 2 by norm_num] using (one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n)
      rw [← Nat.add_assoc,pow_succ]
      push_cast
      linarith [p.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left n m))]
    apply le_trans (measureReal_union_le _ _)
    apply le_trans (add_le_add herr ((LimitTest.late_bound ν h _).trans (one_div_le_one_div_of_le (by positivity) pow)))
    push_cast; field_simp; linarith


theorem joint_fusion (eff : LowerOpens ν) {H : Set Path} (J : Path → ℕ → Prop) (hc : IsClosed H) (hm : 0 < ν.real H)
    (hj : ∀ Q, KClosed ν Q → 0 < ν.real (Q ∩ H) → ∀ N : ℕ, ∃ x : Word,
      0 < ν.real ((Q ∩ H) ∩ cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ cyl x, J α n) :
    ∃ α, WeakTwo ν α ∧ Schnorr ν α ∧ PassLimits ν α ∧ ∀ N : ℕ, ∃ n ≥ N, J α n := by
  obtain ⟨α,hw,hs,hl,he⟩ := schnorr_fusion_extra ν eff ((limits_countable ν).image late)
    (by rintro _ ⟨U,hU,rfl⟩; exact LimitTest.tail_closed ν eff hU) J hc hm hj
  refine ⟨α,hw,hs,fun U hU => ?_,he⟩
  obtain ⟨m,hm⟩ := hl (late U) ⟨U,hU,rfl⟩ (geometric_null ν (LimitTest.late_bound ν hU))
  exact eventually_atTop.mpr ⟨m+1,fun n hn hα => hm (Set.mem_iUnion.mpr ⟨n-(m+1),by rwa [Nat.add_sub_of_le hn]⟩)⟩

#print axioms PassLimits.staged
#print axioms joint_fusion
end Relative

abbrev LimitTest := Relative.LimitTest coin
abbrev PassLimits := Relative.PassLimits coin

theorem joint_fusion {H : Set Path} (J : Path → ℕ → Prop) (hc : IsClosed H) (hm : 0 < mass H)
    (hj : ∀ Q, KClosed Q → 0 < mass (Q ∩ H) → ∀ N : ℕ, ∃ x : Word,
      0 < mass ((Q ∩ H) ∩ cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ cyl x, J α n) :
    ∃ α, WeakTwo α ∧ Schnorr α ∧ PassLimits α ∧ ∀ N : ℕ, ∃ n ≥ N, J α n :=
  Relative.joint_fusion coin lowerOpens J hc hm hj

#print axioms joint_fusion
end UniversalPrior.Weak
