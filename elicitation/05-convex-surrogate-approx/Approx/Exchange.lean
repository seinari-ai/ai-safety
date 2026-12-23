import Approx.Alternating

/-! # Swapping the two ends of a three-block prefix

The middle block can be empty. No placement assumption on the complement
is needed beyond using the same seats on both sides of the swap.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Arrange
open Ball

variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    {U : Mat X} {D : ℝ} {k l : ℕ}

omit [Fintype A] [Fintype B] in
def join (a : A ↪ X) (b : B ↪ X) (h : ∀ i j, a i ≠ b j) : A ⊕ B ↪ X :=
  ⟨Sum.elim a b,Sum.elim_injective.mpr ⟨a.injective,b.injective,h⟩⟩

theorem split_sum (F : Mat (A ⊕ B)) (h : twin F) :
    ∑ i, ∑ j, F i j = (∑ i, ∑ j, F (.inl i) (.inl j)) + (∑ i, ∑ j, F (.inr i) (.inr j)) +
      2 * ∑ i, ∑ j, F (.inl i) (.inr j) := by
  simp only [Fintype.sum_sum_type,sum_add_distrib]
  rw [sum_comm (f := fun i j => F (Sum.inr i) (Sum.inl j))]
  simp_rw [h (Sum.inr _) (Sum.inl _)]
  ring

theorem restrict (e : A ↪ X) (p : Equiv.Perm A) (r : Place X)
    (hr : ∀ i j, j ∉ Set.range e → (r (e i)).val ≤ (r j).val) (h : spread U D) :
    |∑ i, ∑ j, (term U r (e i) (e j) - U (e i) (e j) *
      w (max (r (e (p i))).val (r (e (p j))).val))| ≤ D := by
  let g := p.viaFintypeEmbedding e
  let F (i j : X) := term U r i j - term U (shift r g) i j
  have hp (i) : g (e i) = e (p i) := p.viaFintypeEmbedding_apply_image _ _
  have hg (i) (hi : i ∉ Set.range e) : g i = i := p.viaFintypeEmbedding_apply_notMem_range _ hi
  have hz (i j) (hi : i ∉ Set.range e) : F i j = 0 := by
    simp only [F,term,shift,Equiv.trans_apply,hg _ hi]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [hp,max_eq_left (hr _ _ hi),max_eq_left (hr _ _ hi),sub_self]
    rw [hg _ hj,sub_self]
  have hh : |∑ i, ∑ j, F i j| ≤ D := by simpa only [F,score,sum_sub_distrib] using h r (shift r g)
  rw [localize (fun i => ∑ j, F i j) e (fun i hi => sum_eq_zero fun j _ => hz _ _ hi)] at hh
  have hu (i) : ∑ j, F (e i) j = ∑ j, F (e i) (e j) := by
    apply localize; intro j hj
    simp only [F,term,shift,Equiv.trans_apply,hp,hg _ hj,max_eq_right (hr _ _ hj),sub_self]
  simp_rw [hu] at hh
  simpa only [F,term,shift,Equiv.trans_apply,hp] using hh

abbrev Three (k l : ℕ) := (Fin k ⊕ Fin k) ⊕ Fin l

def ends (k l : ℕ) : Equiv.Perm (Three k l) :=
  Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

def seat (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) : Three k l → ℕ
  | .inl (.inl i) => (p i).val
  | .inl (.inr i) => k+l+(p i).val
  | .inr j => k+(q j).val

theorem seat_lt (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) (i : Three k l) :
    seat p q i < Fintype.card (Three k l) := by
  simp only [Three,Fintype.card_sum,Fintype.card_fin]
  rcases i with (i|i)|i <;> simp only [seat] <;> omega

theorem seat_inj (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) :
    Function.Injective (seat p q) := by
  rintro ((i|i)|i) ((j|j)|j) he <;> simp only [seat] at he <;> try omega
  · rw [p.injective (Fin.ext he)]
  · rw [p.injective (Fin.ext (Nat.add_left_cancel he))]
  rw [q.injective (Fin.ext (Nat.add_left_cancel he))]

def gain (s t : ℕ) := w t - w (s+t)

theorem experiment (e : Three k l ↪ X) (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l))
    (h : spread U D) :
    |∑ i, ∑ j, U (e i) (e j) * (w (max (seat p q i) (seat p q j)) -
      w (max (seat p q (ends k l i)) (seat p q (ends k l j))))| ≤ D := by
  let f : Three k l ↪ Fin (Fintype.card X) :=
    ⟨fun i => ⟨seat p q i,(seat_lt p q i).trans_le (Fintype.card_le_of_embedding e)⟩,
      fun _ _ h => seat_inj p q (congrArg Fin.val h)⟩
  obtain ⟨r,hr⟩ := arrange e f
  have he (i) : (r (e i)).val = seat p q i := congrArg Fin.val (hr i)
  have hl (i j) (hj : j ∉ Set.range e) : (r (e i)).val ≤ (r j).val := by
    have hs : Function.Bijective (fun i : Three k l =>
        (⟨seat p q i,seat_lt p q i⟩ : Fin (Fintype.card (Three k l)))) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => seat_inj p q (congrArg Fin.val h),by simp⟩
    rw [he]; by_contra! hn
    obtain ⟨a,ha⟩ := hs.2 ⟨_,hn.trans (seat_lt p q i)⟩
    exact hj ⟨a,r.injective (Fin.ext ((he a).trans (congrArg Fin.val ha)))⟩
  simpa only [term,he,mul_sub] using restrict e (ends k l) r hl h

/-- The self terms, the cross-end terms, and the bridge to the middle. -/
theorem exchange (a c : Fin k ↪ X) (b : Fin l ↪ X)
    (hac : ∀ i j, a i ≠ c j) (hab : ∀ i j, a i ≠ b j) (hcb : ∀ i j, c i ≠ b j)
    (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) (ht : twin U) (h : spread U D) :
    |(∑ i, ∑ j, (U (a i) (a j) - U (c i) (c j)) * gain (k+l) (max (p i).val (p j).val)) +
      2 * (∑ i, ∑ j, U (a i) (c j) * (w (k+l+(p j).val) - w (k+l+(p i).val))) +
      2 * (∑ i, ∑ j, (U (a i) (b j) - U (c i) (b j)) * (w (k+(q j).val) - w (k+l+(p i).val)))| ≤ D := by
  let e := join (join a c hac) b (by rintro (i|i) j; exact hab i j; exact hcb i j)
  let F (i j) := U (e i) (e j) * (w (max (seat p q i) (seat p q j)) -
      w (max (seat p q (ends k l i)) (seat p q (ends k l j))))
  have hf : twin F := fun i j => by simp only [F,ht (e i) (e j),max_comm]
  have hs : |∑ i, ∑ j, F i j| ≤ D := experiment e p q h
  rw [split_sum F hf,split_sum (fun i j => F (.inl i) (.inl j)) (fun _ _ => hf _ _),
    Fintype.sum_sum_type] at hs
  have hh (i j) : max (p i).val (k+l+(p j).val) = k+l+(p j).val := max_eq_right (by omega)
  have h₁ (i j) : max (p i).val (k+(q j).val) = k+(q j).val := max_eq_right (by omega)
  have h₂ (i j) : max (k+l+(p i).val) (k+(q j).val) = k+l+(p i).val := max_eq_left (by omega)
  have h₃ (i j) : max (k+l+(p i).val) (p j).val = k+l+(p i).val := max_eq_left (by omega)
  have hi (i : Fin k) : Equiv.sumComm (Fin k) (Fin k) (.inl i) = .inr i := rfl
  have hj (i : Fin k) : Equiv.sumComm (Fin k) (Fin k) (.inr i) = .inl i := rfl
  simp only [F,e,join,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,ends,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply,hi,
    hj,seat,hh,h₁,h₂,h₃,Nat.add_max_add_left,sub_self,mul_zero,
    sum_const_zero,add_zero] at hs
  have alg (x y u v : ℝ) : x * (u-v) + y * (v-u) = (x-y)*(u-v) := by ring
  simp only [← sum_add_distrib,alg] at hs
  exact hs

end ConvexReports.Approx.Arrange
