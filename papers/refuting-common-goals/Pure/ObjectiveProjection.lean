import Pure.ObjectiveMass
import Pure.ObjectiveShells

/-! Discrete two-parameter projection of the three dual coordinates.
For a pair (c,d,z), both c+a d and z+t d must be small.  Each condition
limits one independent parameter to an interval of length O(b/|d|). -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section
variable {b δ x y : ℝ} {A T : Finset ℝ}

def spaced (A : Finset ℝ) (b : ℝ) := ∀ a ∈ A, ∀ t ∈ A, a < t → b ≤ t-a

private theorem span (sep : spaced A b) (ne : A.Nonempty) :
    ((A.card:ℝ)-1)*b ≤ A.max' ne - A.min' ne := by
  induction A using Finset.induction_on_max with
  | empty => simp at ne
  | insert a s lt ih =>
    have ns : a ∉ s := fun ha => lt_irrefl _ (lt a ha)
    rw [card_insert_of_notMem ns,Nat.cast_succ,add_sub_cancel_right]
    by_cases n : s.Nonempty
    · have h := ih (fun i hi j hj => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) n
      have gap := sep (s.max' n) (mem_insert_of_mem (max'_mem _ n)) a (mem_insert_self ..)
        (lt _ (max'_mem _ n))
      linarith only [gap,h,le_max' _ a (mem_insert_self a s),min'_le (insert a s) (s.min' n) (mem_insert_of_mem (min'_mem _ n))]
    · simp [not_nonempty_iff_eq_empty.mp n]

def c (p : Flag 2) := p.c 0/2
def d (p : Flag 2) := p.c 1/2
def z (p : Flag 2) := p.y-pairing p.c p.x

def coll (S : Finset (Flag 2)) (s z : Flag 2 → ℝ) (b : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, if |s p-s q| ≤ 100*b ∧ |z p-z q| ≤ 100*b then (1:ℝ) else 0

def proj (S : Finset (Flag 2)) (a t b : ℝ) := coll S (fun p => c p+a*d p) (fun p => z p+t*d p) b

def ρ (p q : Flag 2) := max |c p-c q| (max |d p-d q| (|z p-z q|/2))

private theorem cap {D v : ℝ} (hδ : 0 < δ) (hb : δ ≤ b) (hb1 : b ≤ 1)
    (range : ∀ a ∈ A, |a| ≤ 3) (sep : spaced A δ) (hd : |v| ≤ 2)
    (bound : D ≤ 100*b+3*|v|) :
    ((A.filter fun a => |x+a*v| ≤ 100*b).card:ℝ) * D ≤ 1306*(b/δ) := by
  let W := A.filter fun a => |x+a*v| ≤ 100*b
  have pb := hδ.trans_le hb
  change (W.card:ℝ)*D ≤ _
  by_cases ne : W.Nonempty
  · have sep' : spaced W δ := fun i hi j hj => sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    have u : |x+W.max' ne*v| ≤ 100*b := (mem_filter.mp (max'_mem _ ne)).2
    have l : |x+W.min' ne*v| ≤ 100*b := (mem_filter.mp (min'_mem _ ne)).2
    have h := abs_sub (x+W.max' ne*v) (x+W.min' ne*v)
    rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (min'_le _ _ (max'_mem _ ne)))] at h
    have len := span sep' ne
    have w : W.card*δ ≤ 7 := by linarith [
      (abs_le.mp (range _ (mem_filter.mp (max'_mem _ ne)).1)).2,
      (abs_le.mp (range _ (mem_filter.mp (min'_mem _ ne)).1)).1]
    rw [← mul_div_assoc,le_div_iff₀ hδ]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg W.card)) hδ.le,
      mul_le_mul_of_nonneg_right w pb.le,h,u,l,mul_le_mul_of_nonneg_right len (abs_nonneg v),
      mul_le_mul_of_nonneg_left hd hδ.le,hb]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_mul]; positivity

private theorem pair {p q : Flag 2} (hp : p.unit) (hq : q.unit)
    (hδ : 0 < δ) (hb : δ ≤ b) (hb1 : b ≤ 1)
    (ra : ∀ a ∈ A, |a| ≤ 1/2) (rt : ∀ t ∈ T, |t| ≤ 3) (sa : spaced A δ) (st : spaced T b) :
    (∑ a ∈ A, ∑ t ∈ T, if |(c p+a*d p)-(c q+a*d q)| ≤ 100*b ∧
      |(z p+t*d p)-(z q+t*d q)| ≤ 100*b then (1:ℝ) else 0) ≤
      1306^2*(b/δ)/b^2*(b/max b (ρ p q))^2 := by
  let U := A.filter fun a => |c p-c q+a*(d p-d q)| ≤ 100*b
  let V := T.filter fun t => |z p-z q+t*(d p-d q)| ≤ 100*b
  have pb := hδ.trans_le hb
  have l : 0 < max b (ρ p q) := pb.trans_le (le_max_left ..)
  have ident (a x y : ℝ) : (x+a*d p)-(y+a*d q) = x-y+a*(d p-d q) := by ring
  simp only [ident]
  have h (a : ℝ) : (∑ t ∈ T, if |c p-c q+a*(d p-d q)| ≤ 100*b ∧
      |z p-z q+t*(d p-d q)| ≤ 100*b then (1:ℝ) else 0) =
      if |c p-c q+a*(d p-d q)| ≤ 100*b then (V.card:ℝ) else 0 := by
    by_cases e : |c p-c q+a*(d p-d q)| ≤ 100*b <;> simp [e,V]
  simp_rw [h]; rw [← sum_filter,sum_const,nsmul_eq_mul]
  change (U.card:ℝ)*V.card ≤ _
  by_cases ne : U.Nonempty ∧ V.Nonempty
  · obtain ⟨⟨a,ha⟩,⟨t,ht⟩⟩ := ne
    obtain ⟨aA,ay⟩ := mem_filter.mp ha; obtain ⟨tT,ty⟩ := mem_filter.mp ht
    have hd : |d p-d q| ≤ 2 := by unfold d; rw [← sub_div,abs_div]; norm_num; linarith [hp.2.2 1,hq.2.2 1,abs_sub (p.c 1) (q.c 1)]
    have ar (a) (ha : a ∈ A) : |a| ≤ 3 := by linarith [ra a ha]
    have r (s v : ℝ) (hs : |s| ≤ 3) (y : |v+s*(d p-d q)| ≤ 100*b) : |v| ≤ 100*b+3*|d p-d q| := by
      have t := abs_sub (v+s*(d p-d q)) (s*(d p-d q)); rw [add_sub_cancel_right,abs_mul s] at t
      linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (d p-d q))]
    have bd : max b (ρ p q) ≤ 100*b+3*|d p-d q| :=
      max_le (by linarith [abs_nonneg (d p-d q)]) (max_le (r a _ (ar a aA) ay)
        (max_le (by linarith [abs_nonneg (d p-d q)]) (by linarith [r t _ (rt t tT) ty,abs_nonneg (z p-z q)])))
    have u := cap (x := c p-c q) hδ hb hb1 ar sa hd bd
    have v := cap (x := z p-z q) pb le_rfl hb1 rt st hd bd
    rw [div_self pb.ne'] at v
    rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 pb.ne'),le_div_iff₀ (pow_pos l 2),sq (max ..),mul_mul_mul_comm]
    exact (mul_le_mul u v (by positivity) (by positivity)).trans (le_of_eq (by ring))
  · rw [not_and_or] at ne; rcases ne with h|h <;> rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero] <;>
      simp only [zero_mul,mul_zero] <;> positivity

variable {S : Finset (Flag 2)} {L r : ℝ}

private theorem ball (unit : ∀ p ∈ S, p.unit) (size : (S.card:ℝ) ≤ L)
    (massBound : ∀ r, b ≤ r → r ≤ 1 → mass S 1 r r ≤ L*r^2)
    (hb : 0 < b) (hr : b ≤ r) (p : Flag 2) (V : Finset (Flag 2)) (sub : V ⊆ S)
    (close : ∀ q ∈ V, ρ p q ≤ r) : (V.card:ℝ) ≤ 388800000 * L*r^2 := by
  have nl := (Nat.cast_nonneg _).trans size
  have pr := hb.trans_le hr
  by_cases small : r ≤ 1
  · let o : Flag 2 := ⟨0,z p,p.c⟩
    have h : (V.card:ℝ) ≤ mass S 1 (4*r) (2*r) := by
      apply le_trans _ (count_le S _ _ _ o); apply Nat.cast_le.mpr; apply card_le_card
      intro q hq
      obtain ⟨cx,h⟩ := max_le_iff.mp (close q hq); obtain ⟨cy,dy⟩ := max_le_iff.mp h
      have dc (i) : |(q.c-p.c) i| ≤ 2*r := by
        rw [Pi.sub_apply,abs_sub_comm]
        unfold c at cx; unfold d at cy; rw [← sub_div,abs_div] at cx cy
        norm_num at cx cy; fin_cases i <;> norm_num <;> linarith
      refine mem_filter.mpr ⟨sub hq,fun i => by simpa [o] using (unit q (sub hq)).1 i,?_,dc⟩
      rw [show offset o q = z q-z p+pairing (q.c-p.c) q.x by
        simp only [offset,o,z,sub_zero,pairing_sub_left]; ring]
      apply (abs_add_le ..).trans; rw [abs_sub_comm (z q)]
      linarith [pairing_le dc (unit q (sub hq)).1]
    have h1 : Radius 1 r r := ⟨one_pos,pr,pr,by simp⟩
    have h2 : Radius 1 (4*r) (2*r) := ⟨one_pos,by positivity,by positivity,by linarith⟩
    have g := mass_grow S h1 h2 le_rfl (by linarith) (by linarith)
    rw [mul_div_cancel_right₀ _ pr.ne',mul_div_cancel_right₀ _ pr.ne'] at g
    norm_num at g; linarith only [h,g,massBound r hr small]
  · have le : (V.card:ℝ) ≤ L := (Nat.cast_le.mpr (card_le_card sub)).trans size
    linarith [le_mul_of_one_le_right nl (one_le_pow₀ (le_of_not_ge small) (n:=2))]

private theorem row_energy (unit : ∀ p ∈ S, p.unit) (size : (S.card:ℝ) ≤ L)
    (massBound : ∀ r, b ≤ r → r ≤ 1 → mass S 1 r r ≤ L*r^2)
    (hb : 0 < b) (hb1 : b ≤ 1) {p : Flag 2} (hp : p ∈ S) :
    (∑ q ∈ S, (b/max b (ρ p q))^2) ≤ (2+(log 2)⁻¹)*(1+|log b|)*(1555200000*L*b^2) := by
  have hi (q) (hq : q ∈ S) : ρ p q ≤ 2 := by
    have c1 (q) (hq : q ∈ S) (i) : |q.c i/2| ≤ 1/2 := by
      rw [abs_div]; norm_num; linarith [(unit q hq).2.2 i]
    have z1 (q) (hq : q ∈ S) : |z q| ≤ 2 := by
      unfold z; apply (abs_sub ..).trans; linarith [(unit q hq).2.1,pairing_le (unit q hq).2.2 (unit q hq).1]
    refine max_le ?_ (max_le ?_ ?_)
    · unfold c; exact (abs_sub ..).trans (by linarith [c1 p hp 0,c1 q hq 0])
    · unfold d; exact (abs_sub ..).trans (by linarith [c1 p hp 1,c1 q hq 1])
    · linarith [abs_sub (z p) (z q),z1 p hp,z1 q hq]
  apply dyadic_shells hb hb1 (ρ p) hi 2 (fun _ => 1555200000*L*b^2)
  · intro j V sub near
    have hr : b ≤ 2^(j+1)*b := le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
    have h := ball unit size massBound hb hr p V sub near
    apply (mul_le_mul_of_nonneg_right h (by positivity)).trans; apply le_of_eq
    rw [pow_succ,inv_pow]; field_simp; ring
  · intro N h; rw [sum_const,nsmul_eq_mul,card_range]
    have nl := (Nat.cast_nonneg _).trans size
    exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The azimuth grid may be finer than the comparison scale; the intercept
slice is taken at the comparison scale. Neither grid has to be complete. -/
theorem projection : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag 2)) (A T : Finset ℝ) (δ b L : ℝ),
    (∀ a ∈ A, |a| ≤ 1/2) → (∀ t ∈ T, |t| ≤ 3) → spaced A δ → spaced T b →
    (∀ p ∈ S, p.unit) → 0 < δ → δ ≤ b → b ≤ 1 → (S.card:ℝ) ≤ L →
    (∀ r, b ≤ r → r ≤ 1 → mass S 1 r r ≤ L*r^2) →
    (∑ a ∈ A, ∑ t ∈ T, proj S a t b) ≤ C*(1+|log b|)*S.card*L*(b/δ) := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨1306^2*(2+(log 2)⁻¹)*1555200000,by positivity,fun S A T δ b L ra rt sa st unit hδ hb hb1 size H => ?_⟩
  have pb := hδ.trans_le hb
  unfold proj coll
  simp_rw [sum_comm (s := T) (t := S)]
  simp_rw [sum_comm (s := A) (t := S)]
  apply (sum_le_sum (s := S) (fun p hp => sum_le_sum (s := S) (fun q hq =>
    pair (unit p hp) (unit q hq) hδ hb hb1 ra rt sa st))).trans
  simp_rw [← mul_sum]
  have h := sum_le_sum (s := S) (fun p hp => row_energy unit size H pb hb1 hp)
  rw [sum_const,nsmul_eq_mul] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans; apply le_of_eq
  field_simp

#print axioms projection
end
end ObjectiveTransport.Triple.CPZProof.Slice
