import ConvexReports.Differences

/-!
# Maximal chains in the subset lattice

A gain on a ranking is a sum of scores of its successive prefixes. Its value
is independent of the ranking iff the prefix score depends just on size.
This identifies the full null space, including interactions of every order.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Chain

variable {X V : Type*} [DecidableEq X] [AddCommMonoid V]

/-- Running sum over the nonempty prefixes, with initial prefix `s`. -/
def walk (f : Finset X → V) (s : Finset X) : List X → V
  | [] => 0
  | x :: t => f (insert x s) + walk f (insert x s) t

theorem append (f : Finset X → V) (s : Finset X) (l r : List X) :
    walk f s (l ++ r) = walk f s l + walk f (s ∪ l.toFinset) r := by
  induction l generalizing s with
  | nil => simp [walk]
  | cons x l ih => simp [walk,ih,add_assoc]

/-- Invariance on every size layer. -/
def level {W : Type*} (f : Finset X → W) := ∀ s t, #s = #t → f s = f t

/-- The graph of single exchanges on each layer is connected. -/
theorem level_of_step {W : Type*} {f : Finset X → W}
    (h : ∀ s i j, i ∉ s → j ∉ s → f (insert i s) = f (insert j s)) : level f := by
  intro s t he
  suffices ∀ n : ℕ, ∀ u : Finset X, #u = #t → #(u \ t) = n → f u = f t from this _ s he rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu hn
    by_cases ht : u ⊆ t
    · rw [eq_of_subset_of_card_le ht hu.ge]
    have ht' : ¬t ⊆ u := fun he' => ht (eq_of_subset_of_card_le he' hu.le).symm.subset
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr ht
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr ht'
    obtain ⟨hiu,hit⟩ := mem_sdiff.mp hi
    obtain ⟨hjt,hju⟩ := mem_sdiff.mp hj
    let v := insert j (u.erase i)
    have hj' : j ∉ u.erase i := fun h' => hju (mem_erase.mp h').2
    have hv : #v = #t := by
      have := card_pos.mpr (show u.Nonempty from ⟨i,hiu⟩)
      rw [show v = _ from rfl,card_insert_of_notMem hj',card_erase_of_mem hiu]
      omega
    have hs : v \ t ⊂ u \ t := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_,fun he' => ?_⟩
      · obtain ⟨hx,hxt⟩ := mem_sdiff.mp hx
        rcases mem_insert.mp hx with rfl|h'
        · exact (hxt hjt).elim
        exact mem_sdiff.mpr ⟨(mem_erase.mp h').2,hxt⟩
      · have hm : i ∈ v := (mem_sdiff.mp (he'.symm ▸ hi : i ∈ v \ t)).1
        have hij : i ≠ j := fun he'' => hju (he'' ▸ hiu)
        simp [v,hij] at hm
    have hw := h (u.erase i) i j (notMem_erase _ _) hj'
    rw [insert_erase hiu] at hw
    exact hw.trans (ih _ ((card_lt_card hs).trans_eq hn) v hv rfl)

/-- Two walks of equal length through the same size layers have equal gain. -/
theorem agree {f : Finset X → V} (hf : level f) {s t : Finset X} {l r : List X}
    (hc : #s = #t) (he : l.length = r.length) (hl : l.Nodup) (hr : r.Nodup)
    (hs : ∀ i ∈ l, i ∉ s) (ht : ∀ i ∈ r, i ∉ t) : walk f s l = walk f t r := by
  induction l generalizing r s t with
  | nil => simp only [List.length_nil,eq_comm,List.length_eq_zero_iff] at he; rw [he]; rfl
  | cons i l ih =>
    cases r with
    | nil => simp at he
    | cons j r =>
      have hi := hs i (by simp)
      have hj := ht j (by simp)
      have hc' : #(insert i s) = #(insert j t) := by
        rw [card_insert_of_notMem hi,card_insert_of_notMem hj,hc]
      obtain ⟨hi',hl⟩ := List.nodup_cons.mp hl
      obtain ⟨hj',hr⟩ := List.nodup_cons.mp hr
      rw [walk,walk,hf _ _ hc']
      apply congrArg (_ + ·)
      refine ih hc' (by simpa using he) hl hr (fun a ha => ?_) (fun a ha => ?_)
      · exact fun h => (mem_insert.mp h).elim (fun e => hi' (e ▸ ha))
          (hs a (List.mem_cons_of_mem _ ha))
      · exact fun h => (mem_insert.mp h).elim (fun e => hj' (e ▸ ha))
          (ht a (List.mem_cons_of_mem _ ha))

variable [Fintype X]

/-- All permutations, represented as lists from best to worst. -/
abbrev Order (X : Type*) [DecidableEq X] [Fintype X] :=
  ↥((univ : Finset X).toList.permutations.toFinset)

theorem valid {l : List X} : l ∈ (univ : Finset X).toList.permutations.toFinset ↔
    l.Perm (univ : Finset X).toList := by rw [List.mem_toFinset,List.mem_permutations]

def ref (X : Type*) [DecidableEq X] [Fintype X] : Order X :=
  ⟨_,valid.mpr (List.Perm.refl _)⟩

theorem complete {l : List X} (hl : l.Nodup) : ∃ r, (l ++ r).Perm (univ : Finset X).toList := by
  let r := (univ \ l.toFinset).toList
  refine ⟨r,(List.perm_ext_iff_of_nodup (hl.append (nodup_toList _) ?_)
    (nodup_toList _)).mpr (fun i => ?_)⟩
  · exact List.disjoint_left.mpr fun a ha h => (mem_sdiff.mp (mem_toList.mp h)).2
      (List.mem_toFinset.mpr ha)
  · simp; tauto

theorem constant_iff (f : Finset X → ℝ) :
    (∀ a b : Order X, walk f ∅ a.val = walk f ∅ b.val) ↔ level f := by
  constructor
  · intro h
    apply level_of_step
    intro s i j hi hj
    by_cases hij : i = j
    · rw [hij]
    have hl : (s.toList ++ [i,j]).Nodup := by
      refine (nodup_toList _).append (by simp [hij]) ?_
      simp [List.disjoint_left]; grind
    obtain ⟨r,hr⟩ := complete hl
    rw [List.append_assoc] at hr
    have hp : (s.toList ++ [j,i] ++ r).Perm (univ : Finset X).toList := by
      rw [List.append_assoc]
      exact ((List.Perm.swap i j r).append_left s.toList).trans hr
    rw [List.append_assoc] at hp
    have e := h ⟨_,valid.mpr hr⟩ ⟨_,valid.mpr hp⟩
    simp only [append,toList_toFinset,empty_union,List.cons_append,List.nil_append,walk,
      insert_comm j i,add_right_inj,add_left_inj] at e
    exact e
  · intro hf a b
    have ha := valid.mp a.property
    have hb := valid.mp b.property
    exact agree hf rfl (ha.length_eq.trans hb.length_eq.symm)
      (ha.nodup_iff.mpr (nodup_toList _)) (hb.nodup_iff.mpr (nodup_toList _))
      (by simp) (by simp)

variable [AddCommGroup W] [Module ℝ W]

def gain (f : Finset X → W →ₗ[ℝ] ℝ) (a : Order X) := walk f ∅ a.val

omit [Fintype X] in
theorem eval (f : Finset X → W →ₗ[ℝ] ℝ) (x : W) (s : Finset X) (l : List X) :
    walk f s l x = walk (fun t => f t x) s l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => rw [walk,walk,LinearMap.add_apply,ih]

theorem tie_iff (f : Finset X → W →ₗ[ℝ] ℝ) (x : W) :
    Rewards.tied (gain f) x ↔ level (fun s => f s x) := by
  simp only [Rewards.tied,gain,eval,constant_iff]

end ConvexReports.Chain
