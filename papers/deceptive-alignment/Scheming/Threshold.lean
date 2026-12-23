import Scheming.Frontier

/-! Eliminate the exposure variables when the goal is a hard margin. -/
namespace Scheming
open Finset

/-- Samples needed to give every r-set among u cells at least k exposures. -/
def tuition (u r k : ℕ) :=
  if u < r ∨ k = 0 then 0 else k + (u-r) * ((k-1)/r + 1)

theorem tuition_lower {r k : ℕ} (hr : 0 < r) (a : Row) (hs : a.safe r k) :
    tuition a.u r k ≤ a.samples := by
  unfold tuition; split
  · exact Nat.zero_le _
  next h =>
    obtain ⟨hu,hk⟩ := not_or.mp h
    have hle := hs.resolve_left hu
    have h1 : k ≤ r*(a.b+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have hc (t : ℕ) (ht : k ≤ r*t) : (k-1)/r + 1 ≤ t := by
      apply (Nat.div_lt_iff_lt_mul hr).mpr; rw [Nat.mul_comm t r]; omega
    have hdec : a.u*a.b = (a.u-r)*a.b + r*a.b := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (le_of_not_gt hu)]
    unfold Row.samples
    by_cases hb : k ≤ r*a.b
    · have := Nat.mul_le_mul_left (a.u-r) (hc _ hb); omega
    · have hh := Nat.mul_le_mul_left (a.u-r) (hc _ h1)
      rw [Nat.mul_add _ a.b 1,Nat.mul_one] at hh
      have := a.extra; omega

theorem tuition_upper (u r k : ℕ) (hr : 0 < r) :
    ∃ a : Row, a.u = u ∧ a.safe r k ∧ a.samples = tuition u r k := by
  unfold tuition; split
  next h =>
    refine ⟨⟨u,0,0,Nat.zero_le _⟩,rfl,?_,by simp [Row.samples]⟩
    rcases h with h|h
    · exact .inl h
    · exact .inr (h.symm ▸ Nat.zero_le _)
  next h =>
    obtain ⟨hu,hk⟩ := not_or.mp h
    let b := (k-1)/r
    have h1 : r*b ≤ k-1 := Nat.mul_div_le _ _
    have h2 : k-1 < r*b + r := by simpa [b,Nat.mul_add] using Nat.lt_mul_div_succ (k-1) hr
    let e := u-r + (k-r*b)
    have he : e ≤ u := by unfold e; omega
    refine ⟨⟨u,b,e,he⟩,rfl,.inr ?_,?_⟩
    · change k ≤ r*b + (r-(u-e)); unfold e; omega
    · change u*b + e = k + (u-r)*(b+1)
      have hdec : u*b = (u-r)*b + r*b := by rw [← Nat.add_mul,Nat.sub_add_cancel (le_of_not_gt hu)]
      rw [Nat.mul_add,Nat.mul_one]; unfold e; omega

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

/-- The entire deterministic sample/query tradeoff, with either tie convention.
Here s i counts trials, not exposures. -/
theorem teaching_iff [Nonempty I] (c : Model I) (hr : ∀ i, 0 < c.r i)
    (n q : ℕ) (m : Mode) (L : ℕ) :
    (∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ Can q t m ∧ Sound t ∧ ¬ Winner c f t L) ↔
    ∃ s : I → ℕ, (∀ i, s i ≤ Fintype.card X) ∧ Fits q s m ∧
      (∑ i, tuition (Fintype.card X - s i) (c.r i) (L - c.d i)) ≤ n := by
  classical
  have post (f : Design I X) (t : Test I X) : posterior c f t ≤ 1 := by
    rw [posterior_le]; simpa using (good_pos c).le
  have reduce : (∃ (f : Design I X) (t : Test I X),
      size f ≤ n ∧ Can q t m ∧ Sound t ∧ ¬ Winner c f t L) ↔ Feasible X c n q m L 1 := by
    simp only [Feasible,winner_iff,not_not,post,and_true]
  rw [reduce,frontier _ _ _ _ _ le_rfl]
  constructor
  · rintro ⟨a,⟨hu,hn,hq⟩,hs,_⟩
    refine ⟨fun i => Fintype.card X - (a i).u,fun _ => Nat.sub_le _ _,hq,le_trans (sum_le_sum ?_) hn⟩
    intro i _
    rw [Nat.sub_sub_self (hu i)]; exact tuition_lower (hr i) (a i) (hs i)
  · rintro ⟨s,hb,hq,hn⟩
    choose a hu hsafe he using fun i =>
      tuition_upper (Fintype.card X - s i) (c.r i) (L - c.d i) (hr i)
    refine ⟨a,⟨fun i => by rw [hu]; exact Nat.sub_le _ _,?_,?_⟩,hsafe,by simpa using (good_pos c).le⟩
    · simp only [he]; exact hn
    · apply fits_mono _ hq; intro i; rw [hu, Nat.sub_sub_self (hb i)]

/-- Exact classification, independently of training, for type-specific mask sizes. -/
def Separates (X : Type) [DecidableEq X] (r : I → ℕ) (q : ℕ) (m : Mode) :=
  ∃ t : Test I X, Can q t m ∧ Sound t ∧ ∀ i s, s.card = r i → t i s = true

theorem audit_iff (r : I → ℕ) (hr : ∀ i, 0 < r i) (q : ℕ) (m : Mode) :
    Separates X r q m ↔ Fits q (fun i => Fintype.card X + 1 - r i) m := by
  rw [Separates,detection_iff (fun i (s : Finset X) => s.card = r i)]
  constructor
  · rintro ⟨z,hq,hh⟩
    apply fits_mono _ hq; intro i
    by_contra! hn
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq (s := (z i)ᶜ) (n := r i) (by rw [card_compl]; omega)
    obtain ⟨x,hx,hxs⟩ := hh i s he
    exact mem_compl.mp (hs hxs) hx
  · intro hq
    choose z _ hz using fun i => exists_subset_card_eq (s := (univ : Finset X))
      (n := Fintype.card X + 1 - r i) (by rw [card_univ]; have := hr i; omega)
    refine ⟨z,by simpa only [hz] using hq,?_⟩
    intro i s he; by_contra! hn
    have hs : s ⊆ (z i)ᶜ := fun x hx => mem_compl.mpr (fun hz => hn x hz hx)
    have hpos := hr i
    have := card_le_card hs; rw [card_compl,hz] at this; omega

/-- Knowing just an upper bound on the number of recognized cells yields the
same query price, even if the policy does not optimize its inner objective. -/
theorem bounded_iff (B : I → ℕ) (hb : ∀ i, B i < Fintype.card X) (q : ℕ) (m : Mode) :
    (∃ t : Test I X, Can q t m ∧ Sound t ∧
      ∀ i s, Fintype.card X - s.card ≤ B i → t i s = true) ↔
    Fits q (fun i => B i + 1) m := by
  let r := fun i => Fintype.card X - B i
  have hr (i) : 0 < r i := Nat.sub_pos_of_lt (hb i)
  have priceEq : (fun i => Fintype.card X + 1 - r i) = (fun i => B i + 1) := by
    funext i; unfold r; have := hb i; omega
  rw [← priceEq,← audit_iff r hr,Separates,detection_iff,detection_iff]
  constructor
  · rintro ⟨z,hz,hh⟩
    refine ⟨z,hz,?_⟩; intro i s hs; apply hh; rw [hs]; unfold r; omega
  · rintro ⟨z,hz,hh⟩
    refine ⟨z,hz,?_⟩; intro i s hs
    obtain ⟨u,hu,he⟩ := exists_subset_card_eq (s := s) (n := r i) (by unfold r; omega)
    obtain ⟨x,hx,hxu⟩ := hh i u he
    exact ⟨x,hx,hu hxu⟩

/-- An unbounded, exact fixed/adaptive gap for the *same* binary decision. -/
theorem audit_gap {d r : ℕ} (hi : Fintype.card I = 2^d) (hr : 0 < r)
    (hm : r ≤ Fintype.card X) (q : ℕ) :
    (Separates X (fun _ : I => r) q .adaptive ↔ d + (Fintype.card X + 1 - r) ≤ q) ∧
    (Separates X (fun _ : I => r) q .fixed ↔ 2^d * (Fintype.card X + 1 - r) ≤ q) := by
  have h : Fintype.card X + 1 - r ≠ 0 := by omega
  simp only [audit_iff _ (fun _ => hr),Fits,price,if_neg h,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,hi,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2),iff_self,and_self]

end Scheming
