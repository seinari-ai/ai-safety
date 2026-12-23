import Approx.Full

/-!
# Total variation along a pair of chains

A one-exchange bound at every rank loses an extra factor of n. Instead
charge each exchange to growth in the spread of partial chain sums. The
potential is the sum of those spreads along the current chain. Moving an
item to the front telescopes in this potential, with two endpoint costs.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain

variable {X : Type*} [DecidableEq X] {D : ℝ} {f : Finset X → ℝ} {i j : X} {s : Finset X}

/-- The possible differences of chain sums ending at s. -/
def diffs (f : Finset X → ℝ) (s : Finset X) :=
  let a := s.toList.permutations.toFinset
  (a ×ˢ a).image fun p => walk f ∅ p.1 - walk f ∅ p.2

theorem mem {x : ℝ} : x ∈ diffs f s ↔ ∃ l r : List X, l.Perm s.toList ∧ r.Perm s.toList ∧
    walk f ∅ l - walk f ∅ r = x := by simp [diffs, and_assoc]

theorem zero : 0 ∈ diffs f s := mem.mpr ⟨_,_,List.Perm.refl _,List.Perm.refl _,sub_self _⟩

def width (f : Finset X → ℝ) (s : Finset X) := (diffs f s).max' ⟨0,zero⟩

theorem nonneg : 0 ≤ width f s := le_max' _ _ zero

theorem attain (f : Finset X → ℝ) (s : Finset X) :
    ∃ l r : List X, l.Perm s.toList ∧ r.Perm s.toList ∧ walk f ∅ l - walk f ∅ r = width f s :=
  mem.mp (max'_mem _ _)

theorem eq_set {l : List X} (h : l.Perm s.toList) : l.toFinset = s := by
  ext; rw [List.mem_toFinset,h.mem_iff,mem_toList]

theorem extend {l : List X} (h : l.Perm s.toList) (hi : i ∉ s) :
    (l ++ [i]).Perm (insert i s).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq _ (nodup_toList _)
  · simp [eq_set h]
  exact (h.nodup_iff.mpr (nodup_toList _)).append (by simp)
    (by simp [h.mem_iff]; grind)

theorem two (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    width f s + (f (insert i s) - f (insert j s)) ≤ width f (insert i (insert j s)) := by
  obtain ⟨l,r,hl,hr,he⟩ := attain f s
  apply le_max'
  apply mem.mpr
  have hp := extend (extend hl hi) (i := j) (by simp [hj,Ne.symm hne])
  rw [insert_comm] at hp
  refine ⟨_,_,hp,extend (extend hr hj) (i := i) (by simp [hi,hne]),?_⟩
  simp only [List.append_assoc,List.cons_append,List.nil_append,Chain.append,empty_union,
    eq_set hl,eq_set hr,walk,insert_comm j i]
  linarith

theorem step (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    |f (insert i s) - f (insert j s)| ≤ width f (insert i (insert j s)) - width f s := by
  have ha := two (f := f) hi hj hne
  have hb := two (f := f) hj hi (Ne.symm hne)
  rw [insert_comm] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bound [Fintype X] (h : ∀ a b : Order X, |walk f ∅ a.val - walk f ∅ b.val| ≤ D)
    (s : Finset X) : width f s ≤ D := by
  obtain ⟨l,r,hl,hr,he⟩ := attain f s
  obtain ⟨t,ht⟩ := complete (hl.nodup_iff.mpr (nodup_toList _))
  have hp := ((hr.trans hl.symm).append_right t).trans ht
  have hu := (le_abs_self _).trans (h ⟨_,valid.mpr ht⟩ ⟨_,valid.mpr hp⟩)
  simpa only [Chain.append,empty_union,eq_set hl,eq_set hr,add_sub_add_right_eq_sub,he] using hu

def atRank (s : Finset X) (l : List X) (k : ℕ) := s ∪ (l.take k).toFinset

def travel (f : Finset X → ℝ) (s : Finset X) (l r : List X) :=
  ∑ k ∈ range l.length, |f (atRank s l (k+1)) - f (atRank s r (k+1))|

theorem still (l : List X) : travel f s l l = 0 := by simp [travel]

theorem triangle (l r t : List X) (h : l.length = r.length) :
    travel f s l t ≤ travel f s l r + travel f s r t := by
  unfold travel
  rw [← h,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem next (l r : List X) : travel f s (i::l) (j::r) =
    |f (insert i s) - f (insert j s)| +
      ∑ k ∈ range l.length, |f (atRank (insert i s) l (k+1)) - f (atRank (insert j s) r (k+1))| := by
  simp [travel,sum_range_succ',atRank,add_comm]

theorem aligned (l r : List X) : travel f s (i::l) (i::r) = travel f (insert i s) l r := by
  rw [next,sub_self,abs_zero,zero_add]; rfl

theorem move (h : ∀ t, width f t ≤ D) (l r : List X) (hl : (l ++ i :: r).Nodup)
    (hs : ∀ a ∈ l ++ i :: r, a ∉ s) :
    travel f s (l ++ i :: r) (i :: (l ++ r)) ≤
      walk (width f) (insert i s) (l ++ r) - walk (width f) s (l ++ i :: r) + 2*D - width f s := by
  induction l generalizing s with
  | nil =>
    simp only [List.nil_append,still,walk]
    linarith [h s,h (insert i s)]
  | cons j l ih =>
    rw [List.cons_append] at hl hs ⊢
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have hij : j ≠ i := fun e => hj (by simp [e])
    have ht := ih hl (s := insert j s) (fun a ha he => (mem_insert.mp he).elim
      (fun e => hj (e ▸ ha)) (hs a (List.mem_cons_of_mem _ ha)))
    have he := step (f := f) (hs j (by simp)) (hs i (by simp)) hij
    rw [List.cons_append,next,walk,walk]
    simp only [travel,atRank,List.take_succ_cons,List.toFinset_cons,union_insert,
      insert_union,insert_comm j i] at ht he ⊢
    linarith

/-- Move the target permutation into place from the left. -/
theorem total (h : ∀ t, width f t ≤ D) {l r : List X} (hp : l.Perm r) (hl : l.Nodup)
    (hs : ∀ a ∈ l, a ∉ s) :
    travel f s l r ≤ 2*D*r.length - walk (width f) s l := by
  induction r generalizing l s with
  | nil =>
    have he := hp.length_eq
    rw [List.length_nil,List.length_eq_zero_iff] at he
    simp [he,still,walk]
  | cons i r ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (hp.mem_iff.mpr (List.mem_cons_self ..))
    have ht := (List.perm_middle.symm.trans hp).cons_inv
    obtain ⟨hi,hb⟩ := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hl)
    have hx := ih (s := insert i s) ht hb (fun x hx e => (mem_insert.mp e).elim
      (fun he => hi (he ▸ hx)) (hs x (List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ hx))))
    have hm := move h _ _ hl hs
    refine (triangle _ (i::(a++b)) _ List.perm_middle.length_eq).trans ?_
    rw [aligned,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hm,hx,nonneg (f := f) (s := s)]

theorem compare [Fintype X] (h : ∀ a b : Order X, |walk f ∅ a.val - walk f ∅ b.val| ≤ D)
    (a b : Order X) : travel f ∅ a.val b.val ≤ 2*D*Fintype.card X := by
  have wa (s : Finset X) (l : List X) : 0 ≤ walk (width f) s l := by
    induction l generalizing s with
    | nil => exact le_rfl
    | cons i l ih => exact add_nonneg nonneg (ih _)
  have ha := valid.mp a.property
  have hb := valid.mp b.property
  refine (total (bound h) (ha.trans hb.symm) (ha.nodup_iff.mpr (nodup_toList _)) (by simp)).trans ?_
  rw [hb.length_eq,length_toList,card_univ]
  exact sub_le_self _ (wa _ _)

end ConvexReports.Approx.Path
