import Pure.ObjectivePhase
import Mathlib.Combinatorics.Pigeonhole

/-! Simultaneous uniformization for arbitrary finite label partitions.
One dyadic degree vector pigeonhole and one finite maximization suffice.
No distinctness or injectivity of the label tuple is needed. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset
noncomputable section
variable {X J A : Type} [Fintype J] [DecidableEq A]

def degree (U : Finset X) (g : X → A) (x : X) := (U.filter (fun z => g z = g x)).card

theorem degree_mono {S U : Finset X} (sub : U ⊆ S) (g : X → A) (x : X) :
    degree U g x ≤ degree S g x := card_le_card (filter_subset_filter _ sub)

theorem degree_range (S : Finset X) (f : J → X → A) (L : ℕ) (size : S.card < 2^L) :
    ∃ U : Finset X, U ⊆ S ∧ S.card ≤ (L+1)^Fintype.card J * U.card ∧
    ∃ D : J → ℕ, ∀ j, (U.image (f j)).card * D j ≤ 2*S.card ∧ ∀ x ∈ U, degree U (f j) x ≤ D j := by
  classical
  let label (x : X) (j : J) : Fin (L+1) := ⟨min L (Nat.log 2 (degree S (f j) x)),
    Nat.lt_succ_of_le (min_le_left _ _)⟩
  have exactLabel (x) (hx : x ∈ S) (j) : (label x j).val = Nat.log 2 (degree S (f j) x) := by
    have pos : degree S (f j) x ≠ 0 := by unfold degree; exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
    exact min_eq_right ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) pos).mpr
      ((card_filter_le _ _).trans_lt size)).le
  obtain ⟨v,_,maxi⟩ := exists_max_image (univ : Finset (J → Fin (L+1)))
    (fun b => (S.filter fun x => label x = b).card) univ_nonempty
  let U := S.filter fun x => label x = v
  have sub : U ⊆ S := filter_subset _ _
  have n := card_le_mul_card_image_of_maps_to (f := label) (s := S) (fun _ _ => mem_univ _) U.card maxi
  refine ⟨U,sub,by simpa [Fintype.card_fun,mul_comm] using n,fun j => 2^(v j).val*2,fun j => ?_⟩
  have hv (x) (hx : x ∈ U) : Nat.log 2 (degree S (f j) x) = (v j).val := by
    rw [← exactLabel x (sub hx) j,(mem_filter.mp hx).2]
  constructor
  · have cap : (U.image (f j)).card * 2^(v j).val ≤ S.card := by
      rw [← smul_eq_mul,← sum_const]
      apply le_trans _ (card_filter_le S (fun z => f j z ∈ U.image (f j)))
      rw [← sum_card_fiberwise_eq_card_filter]; apply sum_le_sum
      rintro _ h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [← hv x hx]
      exact Nat.pow_log_le_self _ (by unfold degree; exact Nat.ne_of_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨sub hx,rfl⟩⟩))
    dsimp; rw [← mul_assoc,mul_comm 2 S.card]; exact Nat.mul_le_mul_right _ cap
  · intro x hx
    dsimp; rw [← hv x hx,← pow_succ]
    exact (degree_mono sub _ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le

def cost (f : J → X → A) (D : J → ℕ) (T : Finset X) := ∑ j, (T.image (f j)).card * D j

theorem drop_cost (f : J → X → A) (D : J → ℕ) (T : Finset X) (j : J) (x) (hx : x ∈ T) :
    cost f D (T.filter (fun z => ¬ f j z = f j x)) + D j ≤ cost f D T := by
  classical
  let W := T.filter (fun z => ¬ f j z = f j x)
  have sub : W.image (f j) ⊆ (T.image (f j)).erase (f j x) := by
    intro a ha; obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨(mem_filter.mp hz).2,mem_image_of_mem _ (mem_filter.mp hz).1⟩
  have le := Nat.succ_le_succ (card_le_card sub)
  rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,card_erase_add_one (mem_image_of_mem _ hx)] at le
  have main := Nat.mul_le_mul_right (D j) le; rw [Nat.add_mul,one_mul] at main
  have other : ∑ i ∈ univ.erase j, (W.image (f i)).card * D i ≤
      ∑ i ∈ univ.erase j, (T.image (f i)).card * D i :=
    sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_le_card (image_subset_image (filter_subset _ _)))
  unfold cost; rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (fun i => (T.image (f i)).card * D i) (mem_univ j)]
  rw [add_assoc]; exact Nat.add_le_add other main

def lossFactor (t L : ℕ) := 4*(t+1)*(L+1)^t

theorem uniform (S : Finset X) (f : J → X → A) (L : ℕ) (size : S.card < 2^L) :
    ∃ T : Finset X, T ⊆ S ∧ S.card ≤ lossFactor (Fintype.card J) L * T.card ∧
      ∀ j x, x ∈ T → ∀ y ∈ T, degree T (f j) x ≤ lossFactor (Fintype.card J) L * degree T (f j) y := by
  classical
  obtain ⟨U,sub,n,D,good⟩ := degree_range S f L size
  let M := lossFactor (Fintype.card J) L
  let score (T : Finset X) : ℤ := M*(T.card:ℤ)-cost f D T
  obtain ⟨T,hT,best⟩ := exists_max_image U.powerset score ⟨U,mem_powerset.mpr Subset.rfl⟩
  have ts := mem_powerset.mp hT
  refine ⟨T,ts.trans sub,?_,fun j x hx y hy => ?_⟩
  · have ub : cost f D U ≤ Fintype.card J * (2*S.card) := by
      simpa [cost] using (sum_le_card_nsmul univ (fun j => (U.image (f j)).card * D j) (2*S.card)
        (fun j _ => (good j).1))
    have lb : Fintype.card J*(2*S.card)+S.card ≤ M*U.card := by
      unfold M lossFactor
      nlinarith [Nat.mul_le_mul_left (4*(Fintype.card J+1)) n]
    have b := best U (mem_powerset.mpr Subset.rfl); unfold score at b
    change S.card ≤ M*T.card
    omega
  · apply le_trans ((degree_mono ts _ _).trans ((good j).2 x (ts hx)))
    let W := T.filter (fun z => ¬ f j z = f j y)
    have b := best W (mem_powerset.mpr ((filter_subset _ _).trans ts))
    have less := drop_cost f D T j y hy
    have eq : degree T (f j) y + W.card = T.card := card_filter_add_card_filter_not _
    have eq' := congrArg (M * ·) eq; rw [Nat.mul_add] at eq'
    unfold score at b
    change cost f D W + D j ≤ _ at less
    change D j ≤ M*degree T (f j) y
    omega

#print axioms uniform
end
end ObjectiveTransport.Triple.CPZProof
