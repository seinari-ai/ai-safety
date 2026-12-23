import ConvexReports.Borda

/-!
# Aggregating preferences into one ordering

On a fixed design with one binary question per edge, maximizing expected
pairwise agreement costs one dimension per edge. In contrast, the net-wins
winner costs the number of vertices minus the number of components.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Paired

variable {X B : Type*} [DecidableEq X] [Fintype X] [Fintype B] (u v : B → X)

def first (i j : X) : List X → ℝ
  | [] => 0
  | x :: l => if x = i then 1 else if x = j then -1 else first i j l

def kemeny (a : Chain.Order X) : Vector B →ₗ[ℝ] ℝ :=
  ∑ b, first (u b) (v b) a.val • LinearMap.proj b

theorem kemeny_apply (a : Chain.Order X) (x : Vector B) :
    kemeny u v a x = ∑ b, first (u b) (v b) a.val * x b := by
  simp [kemeny,LinearMap.sum_apply]

omit [Fintype X] in
theorem unaffected {i j a b : X} (r : List X) (h : ({a,b} : Finset X) ≠ {i,j}) :
    first a b (i::j::r) = first a b (j::i::r) := by
  have h₁ : ¬(i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact h rfl
  have h₂ : ¬(i = b ∧ j = a) := by rintro ⟨rfl,rfl⟩; exact h (pair_comm _ _)
  simp only [first]
  split_ifs <;> grind

/-- Swapping the first two responses isolates a single edge, even in a sparse graph. -/
theorem tie (hd : ∀ b, u b ≠ v b) (hi : Function.Injective (fun b => ({u b,v b} : Finset X)))
    (x : Vector B) (hx : Rewards.tied (kemeny u v) x) : x = 0 := by
  ext b
  obtain ⟨r,hr⟩ := Chain.complete (show [u b,v b].Nodup by simp [hd b])
  have hr' := (List.Perm.swap (u b) (v b) r).trans hr
  have he := hx ⟨_,Chain.valid.mpr hr⟩ ⟨_,Chain.valid.mpr hr'⟩
  rw [kemeny_apply,kemeny_apply,← sum_erase_add _ _ (mem_univ b),
    ← sum_erase_add _ (fun c => first (u c) (v c) (v b::u b::r) * x c) (mem_univ b)] at he
  have ht : (∑ c ∈ univ.erase b, first (u c) (v c) (u b::v b::r) * x c) =
      ∑ c ∈ univ.erase b, first (u c) (v c) (v b::u b::r) * x c := by
    refine sum_congr rfl fun c hc => ?_
    rw [unaffected r (show ({u c,v c} : Finset X) ≠ {u b,v b} from
      fun h => (mem_erase.mp hc).1 (hi h))]
  have hh : first (u b) (v b) (u b::v b::r) * x b = first (u b) (v b) (v b::u b::r) * x b :=
    add_left_cancel ((congrArg (· + first (u b) (v b) (u b::v b::r) * x b) ht).symm.trans he)
  simp [first,(hd b).symm] at hh
  change x b = 0; linarith

theorem order [Nonempty B] (hd : ∀ b, u b ≠ v b)
    (hi : Function.Injective (fun b => ({u b,v b} : Finset X)))
    {m ρ : Vector B} (hp : ∀ b, 0 < ρ b) (hm : ∀ b, ρ b ≤ m b) :
    Exact (fun x : Feedback.Box ρ => Feedback.law m x.val)
      (fun x => Rewards.optimal (kemeny u v) x.val) (Fintype.card B) := by
  have h := Feedback.fixed (Chain.ref X) (kemeny u v) hp hm
  have hinj : Function.Injective (Rewards.diff (kemeny u v) (Chain.ref X)) := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => tie u v hd hi x ((Rewards.zero_iff _ _).mp hx)
  simpa only [Rewards.rank,LinearMap.finrank_range_of_inj hinj,finrank_pi] using h

abbrev Question (X : Type*) := {s : Finset X // #s = 2}

theorem orient (X : Type*) [DecidableEq X] :
    ∃ u v : Question X → X, ∀ b, b.val = {u b,v b} := by
  choose u v _ he using fun b : Question X => card_eq_two.mp b.property
  exact ⟨u,v,he⟩

/-- Any orientation of all two-sets realizes the two exact dimensions on the
same observations. The pair labels may be assigned in either order. -/
theorem complete [Nonempty (Question X)] (a : X) {m ρ : Vector (Question X)}
    (hp : ∀ b, 0 < ρ b) (hm : ∀ b, ρ b ≤ m b) (u v : Question X → X)
    (he : ∀ b, b.val = {u b,v b}) :
    Exact (fun x : Feedback.Box ρ => Feedback.law m x.val)
      (fun x => Rewards.optimal (net u v) x.val) (Fintype.card X - 1) ∧
    Exact (fun x : Feedback.Box ρ => Feedback.law m x.val)
      (fun x => Rewards.optimal (kemeny u v) x.val) ((Fintype.card X).choose 2) := by
  have hi : Function.Injective (fun b => ({u b,v b} : Finset X)) :=
    fun b c h => Subtype.ext ((he b).trans (h.trans (he c).symm))
  have hd (b : Question X) : u b ≠ v b := by
    intro h
    have hc := b.property
    rw [he,h] at hc; simp at hc
  have hc : Fintype.card (Parts u v) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    let q := Quot.mk (edge u v)
    refine ⟨q a,fun z => ?_⟩
    obtain ⟨i,rfl⟩ := Quot.exists_rep z
    by_cases h : i = a
    · rw [h]
    let b : Question X := ⟨{i,a},card_pair h⟩
    have he' : ({i,a} : Finset X) = {u b,v b} := he b
    have hq : q (u b) = q (v b) := Quot.sound ⟨b,rfl,rfl⟩
    have same (j : X) (hj : j ∈ ({i,a} : Finset X)) : q j = q (v b) := by
      rw [he'] at hj
      rcases mem_insert.mp hj with rfl|e
      · exact hq
      rw [mem_singleton.mp e]
    exact (same i (by simp)).trans (same a (by simp)).symm
  have hc' : Fintype.card (Question X) = (Fintype.card X).choose 2 := Fintype.card_finset_len 2
  exact ⟨by simpa only [hc] using choice u v a hp hm,by simpa only [hc'] using order u v hd hi hp hm⟩

end ConvexReports.Paired
