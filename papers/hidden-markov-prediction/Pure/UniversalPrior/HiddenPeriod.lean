import Pure.UniversalPrior.Phase
import Pure.UniversalPrior.Hidden

/-! Choose a common output stem ending at a binary split. Rotate the start
through this stem so the returns precede the split at the scheduled phase. -/
namespace UniversalPrior.Hidden
open Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S) (s : S)

theorem two_bits (hs : Split c s) : ∃ u : Word, ∀ b, 0 < future c s (u++[b]) := by
  obtain ⟨x,y,he,hne,hx,hy⟩ := hs
  induction x using List.reverseRecOn generalizing y with
  | nil => simp at he; exact (hne (List.length_eq_zero_iff.mp he.symm).symm).elim
  | append_singleton x a ih =>
    cases y using List.reverseRecOn with
    | nil => simp at he
    | append_singleton y b =>
      by_cases e : x = y
      · subst y; refine ⟨x,fun t => ?_⟩
        have hab : a ≠ b := fun h => hne (h ▸ rfl)
        rcases (by decide : ∀ a b t : Bool, a ≠ b → t = a ∨ t = b) a b t hab with rfl|rfl <;> assumption
      · apply ih y (by simpa using he) e
        · cases a <;> linarith [future_step c s x,future_nonneg c s (x++[false]),future_nonneg c s (x++[true])]
        · cases b <;> linarith [future_step c s y,future_nonneg c s (y++[false]),future_nonneg c s (y++[true])]

private theorem onward {s t u : S} {x y : Word} (h : 0 < kernel c s x t) (g : 0 < kernel c t y u) :
    0 < kernel c s (x++y) u := by
  rw [kernel_append]
  exact (mul_pos h g).trans_le (single_le_sum (f := fun v => kernel c s x v * kernel c v y u)
    (fun v _ => mul_nonneg (kernel_nonneg _ _ _ _) (kernel_nonneg _ _ _ _)) (mem_univ t))

private theorem some_endpoint {w : Word} (hp : 0 < future c s w) : ∃ t, 0 < kernel c s w t := by
  by_contra! h; exact hp.not_ge (sum_nonpos fun t _ => h t)

theorem bridge (hc : Closed c s) (hs : Split c s) :
    ∃ t : S, Reach c s t ∧ ∃ (u : Word) (D B : ℕ) (r : ℝ), 0 < D ∧ 0 < r ∧
      (∀ b, 0 < future c s (u++[b])) ∧ ∀ y : Word, D ∣ y.length+B+u.length → 0 < future c t y →
        ∃ v : Word, v.length = B ∧ r * future c t y ≤ kernel c t (y++v) s := by
  obtain ⟨u,hu⟩ := two_bits c s hs
  obtain ⟨t,ht⟩ := some_endpoint c s (w := u) (by linarith [future_step c s u,hu true,hu false])
  obtain ⟨a,ha⟩ := some_endpoint c s (hu false)
  obtain ⟨w,hw⟩ := hc a ⟨_,ha⟩
  let p := (u++[false])++w
  let D := p.length
  have hD : 0 < D := by simp [D,p]
  let R := fun a v b => 0 < kernel c a v b
  obtain ⟨B,hB,hb⟩ := Phase.aligned R (by intro a; simp [R]) (onward c)
    (s := s) (fun a y hy => hc a ⟨y,hy⟩) (onward c ha hw) hD
  let A := {a : S // ∃ y, R s y a ∧ D ∣ y.length}
  have ne : Nonempty A := ⟨s,[],by simp [R]⟩
  have route (a : A) : ∃ v : Word, v.length = B ∧ R a.1 v s := by
    obtain ⟨y,h,e⟩ := a.2; exact hb _ y h e
  choose v hv using route
  let _ : Fintype A := Fintype.ofFinite _
  let q (a : A) := kernel c a.1 (v a) s
  obtain ⟨b,_,hm⟩ := exists_min_image univ q univ_nonempty
  have hq : 0 < q b := (hv b).2
  have count : 0 < ((univ : Finset S).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨s,mem_univ _⟩
  refine ⟨t,⟨u,ht⟩,u,D,B,q b / (univ : Finset S).card,hD,div_pos hq count,hu,fun y hd hp => ?_⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (kernel c t y) ⟨s,mem_univ _⟩
  have le : future c t y ≤ (univ : Finset S).card * kernel c t y j := by simpa [future] using sum_le_sum hj
  have hjp := pos_of_mul_pos_right (hp.trans_le le) count.le
  have dv : D ∣ (u++y).length := by
    rw [List.length_append,add_comm]; apply (Nat.dvd_add_iff_left hB).mpr
    rwa [add_right_comm]
  let k : A := ⟨j,u++y,onward c ht hjp,dv⟩
  refine ⟨v k,(hv k).1,?_⟩
  rw [kernel_append]
  calc
    _ ≤ q b / (univ : Finset S).card * ((univ : Finset S).card * kernel c t y j) :=
      mul_le_mul_of_nonneg_left le (div_pos hq count).le
    _ = kernel c t y j * q b := by field_simp
    _ ≤ kernel c t y j * q k := mul_le_mul_of_nonneg_left (hm k (mem_univ _)) hjp.le
    _ ≤ _ := single_le_sum (f := fun a => kernel c t y a * kernel c a (v k) s)
      (fun a _ => mul_nonneg (kernel_nonneg _ _ _ _) (kernel_nonneg _ _ _ _)) (mem_univ j)

#print axioms bridge
end UniversalPrior.Hidden
