import Pure.ObjectiveBoxes

/-! The maximal cell mass has the same logarithmic growth as the maximal
box mass. It suffices to uniformize the fixed-origin label partitions. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset
noncomputable section
variable {k : ℕ}
variable {u v w U V W : ℝ} {p q o : Flag k} {S : Finset (Flag k)}

def mass (S : Finset (Flag k)) (u v w : ℝ) : ℝ := (sSup (Set.range (count S u v w)) : ℕ)

theorem count_le (S : Finset (Flag k)) (u v w : ℝ) (p : Flag k) :
    (count S u v w p : ℝ) ≤ mass S u v w := by
  unfold mass; apply Nat.cast_le.mpr; apply le_csSup _ (Set.mem_range_self p)
  exact ⟨S.card,by rintro _ ⟨x,rfl⟩; exact card_filter_le _ _⟩

theorem attained (S : Finset (Flag k)) (u v w : ℝ) : ∃ p, mass S u v w = count S u v w p := by
  have ne : (Set.range (count S u v w)).Nonempty := ⟨_,Set.mem_range_self ⟨0,0,0⟩⟩
  obtain ⟨p,h⟩ := Nat.sSup_mem ne ⟨S.card,by rintro _ ⟨x,rfl⟩; exact card_filter_le _ _⟩
  exact ⟨p,congrArg Nat.cast h.symm⟩

theorem mass_le_card (S : Finset (Flag k)) (u v w : ℝ) : mass S u v w ≤ S.card := by
  obtain ⟨p,h⟩ := attained S u v w; rw [h]; exact_mod_cast card_filter_le _ _

theorem mass_nonneg (S : Finset (Flag k)) (u v w : ℝ) : 0 ≤ mass S u v w := Nat.cast_nonneg _

theorem cell_le [NeZero k] (S : Finset (Flag k)) (r : Radius u v w) (p : Flag k) :
    (degree S (label u v w) p : ℝ) ≤ mass S u v w := by
  apply le_trans _ (count_le S u v w p)
  apply Nat.cast_le.mpr; apply card_le_card; intro q h; obtain ⟨m,e⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨m,one_cell r e.symm⟩

theorem mass_pos [NeZero k] (h : S.Nonempty) (r : Radius u v w) : 0 < mass S u v w := by
  obtain ⟨p,hp⟩ := h
  refine lt_of_lt_of_le ?_ (cell_le S r p); apply Nat.cast_pos.mpr
  unfold degree; exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩

theorem box_mono (x : u ≤ U) (y : v ≤ V) (z : w ≤ W) (h : box u v w p q) : box U V W p q :=
  ⟨fun i => (h.1 i).trans x,h.2.1.trans y,fun i => (h.2.2 i).trans z⟩

theorem mass_mono (S : Finset (Flag k)) (x : u ≤ U) (y : v ≤ V) (z : w ≤ W) :
    mass S u v w ≤ mass S U V W := by
  obtain ⟨p,h⟩ := attained S u v w; rw [h]
  apply le_trans _ (count_le S U V W p)
  apply Nat.cast_le.mpr; apply card_le_card; intro q h; obtain ⟨m,e⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨m,box_mono x y z e⟩

theorem mass_fiber [NeZero k] (r : Radius u v w) (R : Radius U V W)
    (x : u ≤ U) (y : v ≤ V) (z : w ≤ W) {B : ℝ} (nb : 0 ≤ B)
    (h : ∀ p ∈ S, (degree S (label u v w) p : ℝ) ≤ B) :
    mass S U V W ≤ B * (30^(2*k+1) * (U/u)^k * (V/v) * (W/w)^k) := by
  classical
  obtain ⟨o,eq⟩ := attained S U V W
  let E := S.filter (box U V W o)
  let g (p : Flag k) := shiftCode u v w o (label u v w p)
  let T := binsVec k U u ×ˢ binsVec k W w ×ˢ bins V v
  have maps (p) (hp : p ∈ E) : g p ∈ T := shifted r R z (mem_filter.mp hp).2
  have cap : E.card ≤ ⌊B⌋₊ * T.card := by
    apply card_le_mul_card_image_of_maps_to maps
    intro a _
    by_cases ne : (E.filter (fun p => g p = a)).Nonempty
    · obtain ⟨p,hp⟩ := ne
      obtain ⟨ps,pe⟩ := mem_filter.mp hp
      apply le_trans _ (Nat.le_floor (h p (mem_filter.mp ps).1))
      apply card_le_card
      intro q hq; obtain ⟨qs,qe⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp qs).1,shift_inj (qe.trans pe.symm)⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp
  have vol : (T.card:ℝ) ≤ 30^(2*k+1) * (U/u)^k * (V/v) * (W/w)^k := by
    simp only [T,card_product,binsVec,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    have aux {a A : ℝ} (ha : 0 < a) (h : a ≤ A) : ((bins A a).card:ℝ)^k ≤ (30*(A/a))^k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (bins_size ha h) k
    apply le_trans (mul_le_mul (aux r.x x) (mul_le_mul (aux r.c z) (bins_size r.y y)
      (by positivity) (by have := r.c; have := R.c; positivity)) (by positivity)
      (by have := r.x; have := R.x; positivity))
    rw [show 2*k+1 = k+k+1 by omega,pow_succ,pow_add,mul_pow,mul_pow]; exact le_of_eq (by ring)
  rw [eq]; exact le_trans (by exact_mod_cast cap : (E.card:ℝ) ≤ (⌊B⌋₊:ℝ)*T.card)
    (mul_le_mul (Nat.floor_le nb) vol (by positivity) nb)

theorem mass_grow [NeZero k] (S : Finset (Flag k)) (r : Radius u v w) (R : Radius U V W)
    (x : u ≤ U) (y : v ≤ V) (z : w ≤ W) :
    mass S U V W ≤ mass S u v w * (30^(2*k+1) * (U/u)^k * (V/v) * (W/w)^k) :=
  mass_fiber r R x y z (mass_nonneg ..) (fun p _ => cell_le S r p)

def EvenAt (S : Finset (Flag k)) (H u v w : ℝ) :=
  ∀ p ∈ S, mass S u v w ≤ H * degree S (label u v w) p

theorem evenAt [NeZero k] {B : ℝ} (nb : 0 ≤ B) (r : Radius u v w)
    (h : ∀ p ∈ S, ∀ q ∈ S, (degree S (label u v w) p : ℝ) ≤ B*degree S (label u v w) q) :
    EvenAt S (30^(2*k+1)*B) u v w := by
  intro q hq
  have t := mass_fiber r r le_rfl le_rfl le_rfl (by positivity : 0 ≤ B*degree S (label u v w) q)
    (fun p hp => h p hp q hq)
  rw [div_self r.x.ne',div_self r.y.ne',div_self r.c.ne',one_pow,mul_one,mul_one,mul_one] at t; linarith

#print axioms mass_grow
#print axioms evenAt
end
end ObjectiveTransport.Triple.CPZProof
