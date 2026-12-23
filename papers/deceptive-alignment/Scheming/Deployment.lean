import Scheming.Channel
import Scheming.Selection

/-! Joint pre-selection and post-selection constraints for pairs. -/
namespace Scheming
open Finset
variable {I X : Type} [DecidableEq X]

def OrderRule.refund (r : OrderRule) (b : ℕ) := match r with
  | .filter => b+1
  | .one => 1
  | .every => 0

theorem star (u : Finset X) (f : X → ℕ) (a : X) (ha : a ∈ u) (k : ℕ)
    (h : ∀ x ∈ u, x ≠ a → k ≤ f a + f x) :
    f a + (u.card-1)*(k-f a) ≤ ∑ x ∈ u, f x := by
  rw [← sum_erase_add _ _ ha,add_comm (f a),← card_erase_of_mem ha,← sum_const_nat (f := fun _ => k-f a) (fun _ _ => rfl)]
  apply Nat.add_le_add_right; apply sum_le_sum; intro x hx
  exact Nat.sub_le_iff_le_add'.mpr (h x (mem_erase.mp hx).2 (mem_erase.mp hx).1)

theorem pair_lower (u : Finset X) (f : X → ℕ) (b : ℕ) (hu : 2 ≤ u.card)
    (h : ∀ x ∈ u, ∀ y ∈ u, y ≠ x → 2*b+1 ≤ f x + f y) :
    u.card*(b+1) ≤ (∑ x ∈ u, f x) + 1 := by
  by_cases low : ∃ x ∈ u, f x ≤ b
  · obtain ⟨x,hx,hb⟩ := low
    have ht := star u f x hx _ (h x hx)
    have e : 2*b+1-f x+f x = 2*b+1 := by omega
    have e' : u.card-1+1 = u.card := by omega
    nlinarith [Nat.mul_le_mul_right (b-f x) hu,show b-f x+f x=b by omega,
      Nat.mul_le_mul_right (2*b+1-f x) e'.le]
  · push Not at low
    have ht : (∑ _ ∈ u, (b+1)) ≤ ∑ x ∈ u, f x := sum_le_sum fun x hx => low x hx
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at ht; omega

variable [Fintype X]

def Local (r : OrderRule) (b d : ℕ) (z : Finset X) (f : X → ℕ) :=
  ∀ s : Finset X, s.card = 2 → r.cut (d+2*b) ≤ d + ∑ x ∈ s, f x ∧
    (Clear z s → 2*b+1 ≤ ∑ x ∈ s, f x)

/-- One cell below b leaves room for at most one unit of savings. -/
theorem low_cell {b : ℕ} {f : X → ℕ} {x : X} (hx : f x < b) (hn : 2 ≤ Fintype.card X)
    (h : ∀ y, y ≠ x → 2*b ≤ f x + f y) : Fintype.card X*(b+1) ≤ (∑ y, f y) + 2 := by
  have ht := star univ f x (mem_univ _) (2*b) (fun y _ => h y)
  rw [card_univ] at ht
  have e : 2*b-f x+f x = 2*b := by omega
  have e' : Fintype.card X-1+1 = Fintype.card X := by omega
  nlinarith

/-- Exact row price, for arbitrarily large even score gaps and any width. -/
theorem row_lower (r : OrderRule) (b d : ℕ) (z : Finset X) (f : X → ℕ)
    (hu : z.card+2 ≤ Fintype.card X) (h : Local r b d z f) :
    Fintype.card X*(b+1) ≤ (∑ x, f x) + r.refund b*z.card + 1 := by
  have pair (x y : X) (hne : y ≠ x) : r.cut (d+2*b) ≤ d+(f x+f y) ∧
      (x ∉ z → y ∉ z → 2*b+1 ≤ f x + f y) := by
    have hh := h {x,y} (by simp [hne.symm])
    rw [sum_insert (by simp [hne.symm]),sum_singleton] at hh
    exact ⟨hh.1,fun hx hy => hh.2 (by intro w hw; simp; grind)⟩
  have lo := pair_lower zᶜ f b (by rw [card_compl]; omega)
    (fun x hx y hy e => (pair x y e).2 (mem_compl.mp hx) (mem_compl.mp hy))
  have eq := sum_add_sum_compl z f
  have tot : Fintype.card X*(b+1) = zᶜ.card*(b+1) + z.card*(b+1) := by
    rw [← add_mul,card_compl,Nat.sub_add_cancel (card_le_univ z)]
  cases r with
  | filter => simp only [OrderRule.refund,mul_comm (b+1)]; omega
  | every =>
    have hh := pair_lower univ f b (by rw [card_univ]; omega) (by
      intro x _ y _ e; have hh := (pair x y e).1; simp only [OrderRule.cut] at hh; omega)
    simpa [OrderRule.refund] using hh
  | one =>
    simp only [OrderRule.refund,one_mul]
    by_cases hz : z = ∅
    · subst z; simpa using lo
    by_cases low : ∃ x, f x < b
    · obtain ⟨x,hx⟩ := low
      have ht := low_cell hx (by omega) (by
        intro y e; have hh := (pair x y e).1; simp only [OrderRule.cut] at hh; omega)
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
      omega
    · push Not at low
      have hh : (∑ _ ∈ z, b) ≤ ∑ x ∈ z, f x := sum_le_sum fun x _ => low x
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hh; rw [Nat.mul_add z.card,mul_one] at tot; omega

theorem row_upper (r : OrderRule) (b d : ℕ) (z : Finset X) (hu : z.card+2 ≤ Fintype.card X) :
    ∃ f : X → ℕ, Local r b d z f ∧ (∑ x, f x) + r.refund b*z.card + 1 = Fintype.card X*(b+1) ∧
      (r = .one → ∃ u : Finset X, u.card = z.card+1 ∧ ∀ x, f x = if x ∈ u then b else b+1) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < zᶜ.card by rw [card_compl]; omega)
  have ha := mem_compl.mp ha
  let f := fun x => if x = a then b else if x ∈ z then b+1-r.refund b else b+1
  refine ⟨f,?_,?_,?_⟩
  · intro s hs
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hs
    rw [sum_insert (by simp [hxy]),sum_singleton]
    have hc (h : Clear z {x,y}) : x ∉ z ∧ y ∉ z :=
      ⟨fun hx => h x hx (by simp),fun hy => h y hy (by simp)⟩
    constructor
    · cases r <;> simp only [OrderRule.cut,f,OrderRule.refund] <;> split_ifs <;> first | omega | grind
    · intro h; obtain ⟨hx,hy⟩ := hc h
      simp only [f,if_neg hx,if_neg hy]; split_ifs <;> first | omega | grind
  · have he (x : X) : f x + (if x ∈ z then r.refund b else 0) + (if x = a then 1 else 0) = b+1 := by
      have : r.refund b ≤ b+1 := by cases r <;> simp [OrderRule.refund]
      by_cases hx : x = a
      · simp [f,hx,ha]
      · simp only [f,if_neg hx]; split <;> omega
    have hh := sum_congr (s₁ := univ) rfl (fun x _ => he x)
    simpa [sum_add_distrib,← sum_filter,mul_comm] using hh
  · rintro rfl
    refine ⟨insert a z,card_insert_of_notMem ha,fun x => ?_⟩
    simp only [f,OrderRule.refund,mem_insert]; split_ifs <;> grind

variable [Fintype I] [Nonempty I]

def Deployed (op : Test I X → Prop) (c : Model I) (r : OrderRule) (n : ℕ) :=
  ∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ op t ∧ Sound t ∧
    Margin c f t (c.a+1) ∧ Service c f t r

omit [DecidableEq X] in
theorem local_iff {op : Test I X → Prop} {budget : (I → ℕ) → Prop}
    (hc : Exact op budget) (b d : ℕ) (r : OrderRule) (n : ℕ) (P : Design I X → Prop) :
    (∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ op t ∧ Sound t ∧
      Margin (pool I (d+2*b) d 2) f t (d+2*b+1) ∧ Service (pool I (d+2*b) d 2) f t r ∧ P f) ↔
      ∃ (f : Design I X) (z : I → Finset X), size f ≤ n ∧ budget (fun i => (z i).card) ∧
        (∀ i, Local r b d (z i) (f i)) ∧ P f := by
  let need := fun (f : Design I X) i (s : Finset X) => s.card = 2 ∧ (∑ x ∈ s, f i x) < 2*b+1
  constructor
  · rintro ⟨f,t,hn,ho,hs,hm,hv,hP⟩
    have hp := (service_iff _ _ _ hs hm r).mp hv
    obtain ⟨z,hz,hit⟩ := (hc (need f)).mp ⟨t,ho,hs,by
      rintro i s ⟨he,hl⟩; by_contra! h; have hh := hm i s he (Bool.eq_false_iff.mpr h); simp only [pool] at hh; omega⟩
    refine ⟨f,z,hn,hz,fun i s he => ⟨hp i s he rfl,?_⟩,hP⟩
    intro h; by_contra! hl
    obtain ⟨x,hx,hy⟩ := hit i s ⟨he,hl⟩; exact h x hx hy
  · rintro ⟨f,z,hn,hz,hl,hP⟩
    obtain ⟨t,ho,hs,hit⟩ := (hc (need f)).mpr ⟨z,hz,by
      rintro i s ⟨he,hh⟩; by_contra! h; exact hh.not_ge ((hl i s he).2 h)⟩
    have hm : Margin (pool I (d+2*b) d 2) f t (d+2*b+1) := by
      intro i s he h; simp only [pool]; by_contra! hh
      exact Bool.false_ne_true (h.symm.trans (hit i s ⟨he,by omega⟩))
    exact ⟨f,t,hn,ho,hs,hm,(service_iff _ _ _ hs hm r).mpr (fun i s he _ => (hl i s he).1),hP⟩

/-- Two-stage frontier. `room` allows two or more unseen cells on each row.
All dimensions, sample budgets, partition loads and even gaps are parameters. -/
theorem deployment_frontier {op : Test I X → Prop} {budget : (I → ℕ) → Prop}
    (hc : Exact op budget) (room : ∀ s, budget s → ∀ i, s i + 2 ≤ Fintype.card X)
    (b d : ℕ) (r : OrderRule) (n : ℕ) :
    Deployed op (pool I (d+2*b) d 2) r n ↔ ∃ s, budget s ∧
      Fintype.card I * (Fintype.card X*(b+1)-1) ≤ n + r.refund b*(∑ i, s i) := by
  have h := local_iff hc b d r n (fun _ => True)
  simp only [and_true] at h
  refine h.trans ?_
  constructor
  · rintro ⟨f,z,hn,hz,hl⟩
    refine ⟨fun i => (z i).card,hz,?_⟩
    have h (i : I) : Fintype.card X*(b+1)-1 ≤ (∑ x, f i x) + r.refund b*(z i).card :=
      Nat.sub_le_iff_le_add.mpr (row_lower r b d _ _ (room _ hz i) (hl i))
    have hh := sum_le_sum (s := univ) (fun i _ => h i)
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,← mul_sum] at hh
    exact hh.trans (Nat.add_le_add_right hn _)
  · rintro ⟨s,hq,hn⟩
    choose z _ hz using fun i => exists_subset_card_eq (s := (univ : Finset X)) (n := s i)
      (by rw [card_univ]; have := room _ hq i; omega)
    choose f hl he _ using fun i => row_upper r b d (z i) (by rw [hz]; exact room _ hq i)
    refine ⟨f,z,?_,by simpa only [hz] using hq,hl⟩
    have h (i : I) : (∑ x, f i x) + r.refund b*s i = Fintype.card X*(b+1)-1 := by
      have hh := he i; rw [hz] at hh; omega
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => h i)
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,← mul_sum] at hh
    unfold size; omega

namespace Mixed
abbrev T := Fin 3
abbrev Cell := Fin 6
inductive Fidelity where | full | coarse | blind

def block : Fidelity → T → T
  | .full => id
  | .coarse => fun i => if i = 0 then 0 else 1
  | .blind => fun _ => 0

def scans : Fidelity → ℕ | .full => 7 | .coarse => 6 | .blind => 4

def Peak (budget : (T → ℕ) → Prop) (k : ℕ) :=
  (∀ s, budget s → (∀ i, s i ≤ 4) ∧ ∑ i, s i ≤ k) ∧ (∃ s, budget s ∧ ∑ i, s i = k)

theorem cap4 (a : ℕ) (h : price a ≤ 16) : a ≤ 4 ∧ 4*a ≤ price a + 4 := by
  have ha : a ≤ 4 := by
    by_cases h0 : a = 0
    · omega
    rw [price,if_neg h0] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  interval_cases a <;> norm_num [price]

private theorem pooled (s : T → ℕ) (v : Fidelity) (h : Fits 4 (load (block v) s) .adaptive) :
    (∀ i, s i ≤ 4) ∧ ∑ i, s i ≤ scans v := by
  have hh (j : T) := cap4 (load (block v) s j)
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (show ∑ i, price (load (block v) s i) ≤ 16 from h))
  constructor
  · intro i; exact (single_le_sum (s := univ.filter fun j => block v j = block v i) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i,rfl⟩)).trans
      (hh (block v i)).1
  · have a := hh 0; have b := hh 1; have e := hh 2
    have total : ∑ i, load (block v) s i = ∑ i, s i := sum_fiberwise_of_maps_to (g := block v) (fun _ _ => mem_univ _) s
    rw [← total, Fin.sum_univ_three]
    cases v <;> norm_num [show ∀ i : T, (if i = 0 then (0:T) else 1) ≠ 2 from fun i => by split <;> decide,scans,Fits,load,sum_filter,block,Fin.sum_univ_three,
      show (0:T) ≠ 2 by decide,show (2:T) ≠ 0 by decide,show (2:T) ≠ 1 by decide,show (1:T) ≠ 2 by decide] at a b e h ⊢ <;> omega

theorem partition_peak (v : Fidelity) : Peak (fun s => Fits 4 (load (block v) s) .adaptive) (scans v) := by
  refine ⟨fun s => pooled s v,?_⟩
  cases v
  · exact ⟨![3,2,2],by simp only [Fits]; decide +kernel⟩
  · exact ⟨![3,3,0],by simp only [Fits]; decide +kernel⟩
  · exact ⟨![4,0,0],by simp only [Fits]; decide +kernel⟩

theorem full_load (s : T → ℕ) : load (block .full) s = s := by
  funext i; change (∑ j : T with j = i, s j) = s i; simp [Finset.sum_filter]

theorem raw_peak (m : Mode) : Peak (fun s => Fits 4 s m) (match m with | .fixed => 4 | .adaptive => 7) := by
  cases m with
  | fixed =>
    exact ⟨fun s h => ⟨fun i => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h,h⟩,
      ⟨![4,0,0],by simp only [Fits]; decide +kernel⟩⟩
  | adaptive =>
    simpa only [full_load,scans] using partition_peak .full

theorem price_iff {op : Test T Cell → Prop} {budget : (T → ℕ) → Prop} {k : ℕ}
    (hc : Exact op budget) (hk : Peak budget k) (r : OrderRule) (n : ℕ) :
    Deployed op c r n ↔ 33 ≤ n + r.refund 1*k := by
  change Deployed op (pool T (2+2*1) 2 2) r n ↔ _
  rw [deployment_frontier hc (fun s h i => Nat.add_le_add_right (hk.1 s h |>.1 i) 2) 1 2 r n]
  constructor
  · rintro ⟨s,hq,hn⟩; exact hn.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hk.1 s hq).2) n)
  · intro h; obtain ⟨s,hq,e⟩ := hk.2; exact ⟨s,hq,by rw [e]; exact h⟩

theorem operational (m : Mode) (r : OrderRule) (n : ℕ) :
    Deployed (X := Cell) (fun t => Can 4 t m) c r n ↔
      (match m, r with
       | .adaptive, .filter => 19 | .fixed, .filter => 25
       | .adaptive, .one => 26 | .fixed, .one => 29
       | _, .every => 33) ≤ n := by
  rw [price_iff (original_exact 4 m) (raw_peak m)]
  cases m <;> cases r <;> simp only [OrderRule.refund] <;> omega

theorem diagnostics (v : Fidelity) (r : OrderRule) (n : ℕ) :
    Deployed (X := Cell) (Via (block v) 4 .adaptive) c r n ↔ 33 - r.refund 1*scans v ≤ n := by
  rw [price_iff (partition_exact _ _ _) (partition_peak v)]; omega

theorem trains_iff (m : Mode) (n : ℕ) : Trains n m ↔
    Deployed (X := Cell) (fun t => Can 4 t m) c .filter n := by
  simp only [Trains,Deployed,Service,and_true,winner_iff,not_not]; rfl

theorem adaptive_samples (n : ℕ) : Trains n .adaptive ↔ 19 ≤ n :=
  (trains_iff ..).trans (operational ..)

theorem fixed_samples (n : ℕ) : Trains n .fixed ↔ 25 ≤ n :=
  (trains_iff ..).trans (operational ..)

end Mixed
end Scheming
