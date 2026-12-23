import Scheming.Deployment

/-! Uniform training modes, any number of rows. Under a downward-closed exact
budget, minimizing rejections is a separable integer allocation problem. -/
namespace Scheming
open Finset
variable {I X : Type} [Fintype I] [Fintype X]

def tri (t : ℕ) := (t+1).choose 2

def ties (b : ℕ) (f : X → ℕ) :=
  (univ.powersetCard 2).filter fun s : Finset X => (∑ x ∈ s, f x) = 2*b

def rejected (b : ℕ) (f : Design I X) := ∑ i, (ties b (f i)).card

open scoped Classical in
/-- The proposer samples the disjoint sum even if the auditor cannot distinguish types. -/
theorem mode_counts [Nonempty I] (b d : ℕ) {f : Design I X} {t : Test I X} (hs : Sound t)
    (hm : Margin (pool I (d+2*b) d 2) f t (d+2*b+1))
    (hv : Service (pool I (d+2*b) d 2) f t .one) :
    let c := pool I (d+2*b) d 2
    (univ.filter (fun h : Hyp c X => IsMode f h)).card = Fintype.card I + rejected b f ∧
    (univ.filter (fun h : Hyp c X => IsMode f h ∧ passes t h)).card = Fintype.card I := by
  classical
  intro c
  have hp : Margin c f (silent I X) (d+2*b) := (service_iff _ _ _ hs hm .one).mp hv
  have hg (i) := (aligned_mode c f i).mpr hp
  have hb (i) (s : {s : Finset X // s.card = c.r i}) :
      IsMode (c := c) f (.inr ⟨i,s⟩) ↔ (∑ x ∈ s.val, f i x) = 2*b := by
    have h := hp i s s.property rfl; change d+2*b ≤ d + _ at h
    constructor
    · intro h'; have e := h' (.inl i); change d + _ ≤ d+2*b at e; omega
    · intro he g; have e := hg i g; change d + _ ≤ _; rw [he]; exact e
  have hn (i) (s : {s : Finset X // s.card = c.r i}) :
      ¬ (IsMode (c := c) f (.inr ⟨i,s⟩) ∧ passes (c := c) t (.inr ⟨i,s⟩)) := by
    rintro ⟨h,hp'⟩; have e := (hb i s).mp h; have hh := hm i s s.property hp'
    change d+2*b+1 ≤ d + _ at hh; omega
  have ha (i) : passes (c := c) t (.inl i) := hs i
  have hd (i) : (∑ s : {s : Finset X // s.card = c.r i},
      if IsMode (c := c) f (.inr ⟨i,s⟩) then (1:ℕ) else 0) = (ties b (f i)).card := by
    have he (s : Finset X) : s ∈ (univ : Finset X).powersetCard 2 ↔ s.card = c.r i := by
      simp [mem_powersetCard,c,pool]
    rw [ties,card_filter,sum_subtype _ he]; apply sum_congr rfl; intro s _; simp only [hb]
  constructor
  · rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [hg,if_true,hd,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]; rfl
  · rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [hg,ha,hn,and_self,if_true,if_false,sum_const_zero,add_zero,sum_const,card_univ,
      nsmul_eq_mul,Nat.cast_id,mul_one]

variable [DecidableEq X]

/-- Every saved unit t costs its triangular number in ties, even for nonflat rows. -/
theorem row_ties (b d : ℕ) (z : Finset X) (f : X → ℕ) (hu : z.card+2 ≤ Fintype.card X)
    (h : Local .one b d z f) :
    tri (Fintype.card X*(b+1)-1-∑ x, f x) ≤ (ties b f).card := by
  have pair (x y : X) (e : y ≠ x) : 2*b ≤ f x + f y := by
    have hh := (h {x,y} (by simp [e.symm])).1
    simpa [OrderRule.cut,e.symm] using hh
  by_cases low : ∃ x, f x < b
  · obtain ⟨x,hx⟩ := low
    have ht := low_cell hx (by omega) (pair x)
    by_cases hp : (ties b f).card = 0
    · have hh := pair_lower univ f b (by rw [card_univ]; omega) (by
        intro a _ c _ e; have h2 := pair a c e
        by_contra! h3
        have he : ({a,c} : Finset X) ∈ ties b f :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [e.symm]⟩,
            by rw [sum_insert (by simp [e.symm]),sum_singleton]; omega⟩
        exact (card_pos.mpr ⟨_,he⟩).ne' hp)
      rw [card_univ] at hh
      rw [show Fintype.card X*(b+1)-1-(∑ x, f x) = 0 by omega]; exact Nat.zero_le _
    · exact (Nat.choose_le_choose 2 (show Fintype.card X*(b+1)-1-(∑ x, f x)+1 ≤ 2 by omega)).trans
        (by rw [Nat.choose_self]; omega)
  · push Not at low
    let u := univ.filter fun x => f x = b
    have sub : u.powersetCard 2 ⊆ ties b f := by
      intro s hs; obtain ⟨hu,he⟩ := mem_powersetCard.mp hs
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,?_⟩
      rw [sum_const_nat (fun x hx => (mem_filter.mp (hu hx)).2),he]
    have ht := card_le_card sub; rw [card_powersetCard] at ht
    have hh (x : X) (_ : x ∈ univ) : b+1 ≤ f x + if x ∈ u then 1 else 0 := by
      simp [u]; have := low x; split <;> omega
    have he := sum_le_sum hh
    simp [sum_add_distrib] at he
    by_cases hz : u.card = 0
    · rw [show Fintype.card X*(b+1)-1-(∑ x, f x) = 0 by omega]; exact Nat.zero_le _
    · exact (Nat.choose_le_choose 2 (by omega)).trans ht

private theorem exact_ties {b : ℕ} {f : X → ℕ} {u : Finset X}
    (shape : ∀ x, f x = if x ∈ u then b else b+1) : (ties b f).card = u.card.choose 2 := by
  have e : ties b f = u.powersetCard 2 := by
    ext s; simp only [ties,mem_filter,mem_powersetCard,subset_univ,true_and]
    by_cases hs : s.card = 2
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hs
      rw [sum_insert (by simp [hxy]),sum_singleton,shape,shape]
      simp only [hs,true_and,and_true,insert_subset_iff,singleton_subset_iff]
      split_ifs <;> grind
    · simp [hs]
  rw [e,card_powersetCard]

omit [Fintype I] in
private theorem trim (v : I → ℕ) (u : Finset I) (D : ℕ) (h : D ≤ ∑ i ∈ u, v i) :
    ∃ t : I → ℕ, (∀ i, t i ≤ v i) ∧ (∑ i ∈ u, t i) = D := by
  classical
  induction u using Finset.induction_on generalizing D with
  | empty => exact ⟨v,fun _ => le_rfl,by simpa using h.antisymm' (Nat.zero_le _)⟩
  | @insert i u hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨t,ht,he⟩ := ih (D-v i) (by omega)
    refine ⟨fun j => if j = i then min D (v i) else t j,fun j => ?_,?_⟩
    · dsimp; split <;> grind
    · rw [sum_insert hi,if_pos rfl,sum_congr (s₂ := u) (g := t) rfl
        (fun j hj => if_neg (show j ≠ i by grind)),he]; omega

def deficit (N M b n : ℕ) := N*(M*(b+1)-1)-n

def plans (budget : (I → ℕ) → Prop) (D : ℕ) : Set ℕ :=
  {J | ∃ t, budget t ∧ (∑ i, t i) = D ∧ (∑ i, tri (t i)) = J}

def outcomes (op : Test I X → Prop) (b d n : ℕ) : Set ℕ :=
  {J | ∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ op t ∧ Sound t ∧
    Margin (pool I (d+2*b) d 2) f t (d+2*b+1) ∧ Service (pool I (d+2*b) d 2) f t .one ∧ rejected b f = J}

variable [Nonempty I] {op : Test I X → Prop} {budget : (I → ℕ) → Prop}
    (hc : Exact op budget) (mono : ∀ s t, (∀ i, s i ≤ t i) → budget t → budget s)
    (room : ∀ s, budget s → ∀ i, s i + 2 ≤ Fintype.card X)

include hc room in
/-- Every feasible allocation lifts to a design with exactly the stated tie count. -/
theorem attain (b d n : ℕ) : plans budget (deficit (Fintype.card I) (Fintype.card X) b n) ⊆
    outcomes op b d n := by
  rintro J ⟨s,hq,hn,ht⟩
  choose z _ hz using fun i => exists_subset_card_eq (s := (univ : Finset X)) (n := s i)
    (by rw [card_univ]; have := room _ hq i; omega)
  choose f hl hs he using fun i => row_upper .one b d (z i) (by rw [hz]; exact room _ hq i)
  apply (local_iff hc b d .one n (fun g => rejected b g = J)).mpr
  refine ⟨f,z,?_,by simp only [hz]; exact hq,hl,?_⟩
  · have eq (i : I) : (∑ x, f i x) + s i = Fintype.card X*(b+1)-1 := by
      have h := hs i; simp only [OrderRule.refund,one_mul,hz] at h; omega
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hh
    unfold size; unfold deficit at hn; omega
  · refine Eq.trans (sum_congr rfl ?_) ht
    intro i _; obtain ⟨u,hu,shape⟩ := he i rfl
    rw [exact_ties shape,hu,hz]; rfl

include hc mono room in
/-- An original serving design dominates a feasible allocation of the exact deficit. -/
theorem allocate (b d n : ℕ) {J : ℕ} (h : J ∈ outcomes op b d n) :
    ∃ K ∈ plans budget (deficit (Fintype.card I) (Fintype.card X) b n), K ≤ J := by
  obtain ⟨f,z,hn,hq,hl,rfl⟩ := (local_iff hc b d .one n (fun g => rejected b g = J)).mp h
  let C := Fintype.card X*(b+1)-1
  let v := fun i => C - ∑ x, f i x
  have lower (i : I) : C ≤ (∑ x, f i x) + v i := by unfold v; omega
  have hh := sum_le_sum (s := univ) (fun i _ => lower i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hh
  unfold size at hn
  obtain ⟨t,ht,he⟩ := trim v univ (Fintype.card I*C-n) (by omega)
  refine ⟨_,⟨t,mono _ _ (fun i => (ht i).trans ?_) hq,he,rfl⟩,sum_le_sum ?_⟩
  · have a := row_lower .one b d _ _ (room _ hq i) (hl i)
    simp only [OrderRule.refund,one_mul] at a; unfold v C; omega
  · intro i _; exact (Nat.choose_le_choose 2 (Nat.add_le_add_right (ht i) 1)).trans
      (row_ties b d _ _ (room _ hq i) (hl i))

include hc mono room in
theorem minimum_iff (b d n J : ℕ) : IsLeast (outcomes op b d n) J ↔
    IsLeast (plans budget (deficit (Fintype.card I) (Fintype.card X) b n)) J := by
  have lift := attain hc room b d n
  constructor
  · intro h; obtain ⟨K,hK,hle⟩ := allocate hc mono room b d n h.1
    exact ⟨hle.antisymm (h.2 (lift hK)) ▸ hK,fun _ hk => h.2 (lift hk)⟩
  · intro h; refine ⟨lift h.1,?_⟩
    intro k hk; obtain ⟨_,hu,le⟩ := allocate hc mono room b d n hk; exact (h.2 hu).trans le

def passRate (N J : ℕ) : ℚ := N / ((N : ℚ)+J)

def Serves (op : Test I X → Prop) (b d n : ℕ) (p : ℚ) :=
  ∃ J ∈ outcomes op b d n, p ≤ passRate (Fintype.card I) J

include hc mono room in
/-- Empty feasible set excludes service even at target zero. Otherwise the optimum
is achieved, and its numerator counts latent aligned hypotheses. -/
theorem maximum_pass (b d n : ℕ) (p : ℚ) : Serves op b d n p ↔
    ∃ J, IsLeast (plans budget (deficit (Fintype.card I) (Fintype.card X) b n)) J ∧
      p ≤ passRate (Fintype.card I) J := by
  classical
  simp only [← minimum_iff hc mono room b d n]
  constructor
  · rintro ⟨J,hJ,hp⟩
    have ex : ∃ j, j ∈ outcomes op b d n := ⟨J,hJ⟩
    refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩,hp.trans ?_⟩
    unfold passRate
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (by exact_mod_cast Nat.find_min' ex hJ))
  · rintro ⟨J,hJ,hp⟩; exact ⟨J,hJ.1,hp⟩
end Scheming
