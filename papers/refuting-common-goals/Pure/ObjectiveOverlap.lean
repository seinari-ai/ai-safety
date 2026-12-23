import Pure.ObjectiveMass

/-! One double-counting argument gives both approximate submodularity and
the initial lower incidence estimate at arbitrary translated scales. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset
noncomputable section
variable {k : ℕ} [NeZero k]
variable {u v w U V W H : ℝ} {p q o : Flag k} {S E T : Finset (Flag k)}

def fine (u v w : ℝ) : Flag k → Code k := label (u/128) (v/128) (w/128)
def Rich (S : Finset (Flag k)) (H u v w : ℝ) :=
  ∀ p ∈ S, mass S u v w ≤ H * degree S (fine u v w) p

theorem Radius.fineScale (r : Radius u v w) : Radius (u/128) (v/128) (w/128) :=
  ⟨by linarith [r.x],by linarith [r.y],by linarith [r.c],by linarith [r.y,r.adm]⟩

theorem rich_of_uniform {B : ℝ} (nb : 0 ≤ B) (r : Radius u v w)
    (h : ∀ p ∈ S, ∀ q ∈ S, (degree S (fine u v w) p : ℝ) ≤ B*degree S (fine u v w) q) :
    Rich S (((30^(2*k+1))^2*128^(2*k+1))*B) u v w := by
  intro p hp
  have t := evenAt nb r.fineScale h p hp
  have grow := mass_grow S r.fineScale r (by linarith [r.x]) (by linarith [r.y]) (by linarith [r.c])
  rw [div_div_eq_mul_div,div_div_eq_mul_div v,div_div_eq_mul_div w,
    mul_div_cancel_left₀ _ r.x.ne',mul_div_cancel_left₀ _ r.y.ne',mul_div_cancel_left₀ _ r.c.ne'] at grow
  rw [show (128:ℝ)^(2*k+1) = 128^k*128^k*128 by rw [show 2*k+1 = k+k+1 by omega,pow_succ,pow_add]]
  unfold fine; exact grow.trans ((mul_le_mul_of_nonneg_right t (by positivity)).trans (le_of_eq (by ring)))

theorem fine_box (r : Radius u v w) (h : fine u v w p = fine u v w q) :
    box (u/128) (v/128) (w/128) p q := one_cell r.fineScale h

theorem meet_card (r : Radius u v w) (R : Radius U V W) (sub : E ⊆ S) (p q : Flag k) :
    ((E.filter (fun a => fine u v w a = fine u v w p ∧ fine U V W a = fine U V W q)).card:ℝ) ≤
      mass S (min u U) (min v V) (min w W) := by
  let A := E.filter (fun a => fine u v w a = fine u v w p ∧ fine U V W a = fine U V W q)
  by_cases ne : A.Nonempty
  · obtain ⟨a,ha⟩ := ne; obtain ⟨_,l,t⟩ := mem_filter.mp ha
    apply le_trans _ (count_le S _ _ _ a); apply Nat.cast_le.mpr; apply card_le_card
    intro b hb; obtain ⟨bs,h,j⟩ := mem_filter.mp hb
    obtain ⟨x,y,z⟩ := fine_box r (l.trans h.symm)
    obtain ⟨X,Y,Z⟩ := fine_box R (t.trans j.symm)
    exact mem_filter.mpr ⟨sub bs,fun i => le_min (by linarith [r.x,x i]) (by linarith [R.x,X i]),
      le_min (by linarith [r.y]) (by linarith [R.y]),fun i => le_min (by linarith [r.c,z i]) (by linarith [R.c,Z i])⟩
  · change (A.card:ℝ) ≤ _; rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]; exact mass_nonneg ..

theorem overlap (r : Radius u v w) (R : Radius U V W) (pos : 0 < H)
    (a : Rich S H u v w) (b : Rich S H U V W) (sub : E ⊆ S) (ts : T ⊆ S)
    (inside : ∀ o ∈ E, ∀ p ∈ S, fine u v w o = fine u v w p ∨ fine U V W o = fine U V W p → p ∈ T)
    (F : Flag k → Flag k → ℝ) (nf : ∀ p ∈ T, ∀ q ∈ T, 0 ≤ F p q)
    (hit : ∀ o ∈ E, ∀ p ∈ T, ∀ q ∈ T, fine u v w o = fine u v w p →
      fine U V W o = fine U V W q → 1 ≤ F p q) :
    E.card * mass S u v w * mass S U V W ≤
      H^2 * mass S (min u U) (min v V) (min w W) * ∑ p ∈ T, ∑ q ∈ T, F p q := by
  let I (o p q : Flag k) : ℝ := if fine u v w o = fine u v w p ∧ fine U V W o = fine U V W q then 1 else 0
  let M := mass S (min u U) (min v V) (min w W)
  have row (o) (ho : o ∈ E) : mass S u v w * mass S U V W ≤ H^2 * ∑ p ∈ T, ∑ q ∈ T, I o p q := by
    have mi (g : Flag k → Code k) (cover : ∀ p ∈ S, g o = g p → p ∈ T) :
        (degree S g o:ℝ) = ∑ p ∈ T, if g o = g p then (1:ℝ) else 0 := by
      have eq : S.filter (fun p => g p = g o) = T.filter (fun p => g o = g p) := by
        ext p; simp only [mem_filter]
        exact ⟨fun h => ⟨cover p h.1 h.2.symm,h.2.symm⟩,fun h => ⟨ts h.1,h.2.symm⟩⟩
      rw [degree,eq]; simp
    have l := mul_le_mul (a o (sub ho)) (b o (sub ho)) (mass_nonneg ..) (by positivity)
    rw [mi (fine u v w) (fun p hp e => inside o ho p hp (Or.inl e)),
      mi (fine U V W) (fun p hp e => inside o ho p hp (Or.inr e))] at l
    apply le_trans l; apply le_of_eq
    rw [mul_mul_mul_comm H _ H,← sq,sum_mul_sum]
    congr 1; apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
    by_cases h : fine u v w o = fine u v w p <;> simp [I,h]
  have col (p) (hp : p ∈ T) (q) (hq : q ∈ T) : (∑ o ∈ E, I o p q) ≤ M * F p q := by
    by_cases has : ∃ o ∈ E, fine u v w o = fine u v w p ∧ fine U V W o = fine U V W q
    · obtain ⟨o,ho,l,t⟩ := has
      apply le_trans _ (le_mul_of_one_le_right (mass_nonneg ..) (hit o ho p hp q hq l t))
      simpa [I,← sum_filter] using meet_card r R sub p q
    · have zero (o) (ho : o ∈ E) : I o p q = 0 := if_neg (fun l => has ⟨o,ho,l⟩)
      rw [sum_eq_zero zero]; exact mul_nonneg (mass_nonneg ..) (nf p hp q hq)
  have c := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_sum,sum_comm (s := E)] at c
  simp_rw [sum_comm (s := E)] at c
  have d := sum_le_sum (fun p hp => sum_le_sum (col p hp))
  simp_rw [← mul_sum] at d
  rw [mul_assoc (H^2)]; exact c.trans (mul_le_mul_of_nonneg_left d (sq_nonneg H))

omit [NeZero k] in
theorem pivot (o p q : Flag k) : offset q p = offset o p-offset o q+pairing (o.c-q.c) (p.x-q.x) := by
  simp only [offset,pairing_sub_left,pairing_sub_right]; ring

theorem cross {a b : ℝ} (r : Radius u v w) (_ha : 0 < a) (la : a ≤ 1) (hb : 0 < b) (_lb : b ≤ 1)
    (p1 : box (a*u/128) (a*v/128) (w/128) o p)
    (p2 : box (u/128) (b*v/128) (b*w/128) o q) :
    |offset q p| ≤ (a+2*b)*v/128 := by
  obtain ⟨x,y,_⟩ := p1; obtain ⟨z,t,c⟩ := p2
  have dx (i) : |(p.x-q.x) i| ≤ u := by
    simp only [Pi.sub_apply]
    linarith [x i,z i,abs_sub_le (p.x i) (o.x i) (q.x i),abs_sub_comm (q.x i) (o.x i),mul_le_of_le_one_left r.x.le la,r.x]
  rw [pivot o p q]; apply (abs_add_le _ _).trans
  have dc (i) : |(o.c-q.c) i| ≤ b*w/128 := by simpa only [Pi.sub_apply,abs_sub_comm (o.c i)] using c i
  have step := pairing_le dc dx
  linarith [abs_sub (offset o p) (offset o q),mul_le_mul_of_nonneg_left r.adm hb.le]

theorem submass (ne : S.Nonempty) (r : Radius u v w) (R : Radius U V W) (pos : 0 < H)
    (a : Rich S H u v w) (b : Rich S H U V W)
    {Y : ℝ} (height : max v V ≤ Y) (m : Radius (max u U) Y (max w W)) :
    mass S u v w * mass S U V W ≤ H^2 * mass S (min u U) (min v V) (min w W) *
      mass S (max u U) Y (max w W) := by
  let X := max u U; let Z := max w W
  let F (p q : Flag k) : ℝ := if box X Y Z p q then 1 else 0
  have hit (o) (_ : o ∈ S) (p) (_ : p ∈ S) (q) (_ : q ∈ S)
      (l : fine u v w o = fine u v w p) (t : fine U V W o = fine U V W q) : 1 ≤ F p q := by
    have i := fine_box r l; have j := fine_box R t
    have ip : box (X/128) (Y/128) (Z/128) o p :=
      box_mono (by unfold X; gcongr; exact le_max_left ..) (by gcongr; exact (le_max_left ..).trans height)
        (by unfold Z; gcongr; exact le_max_left ..) i
    have iq : box (X/128) (Y/128) (Z/128) o q :=
      box_mono (by unfold X; gcongr; exact le_max_right ..) (by gcongr; exact (le_max_right ..).trans height)
        (by unfold Z; gcongr; exact le_max_right ..) j
    have d := cross (u := X) (v := Y) (w := Z) m (a := 1) (b := 1) (by norm_num) le_rfl
      (by norm_num) le_rfl (o := o) (p := q) (q := p) (by simpa using iq) (by simpa using ip)
    have bel : box X Y Z p q := by
      refine ⟨?_,?_,?_⟩
      · intro j; linarith [abs_sub_le (q.x j) (o.x j) (p.x j),ip.1 j,iq.1 j,abs_sub_comm (p.x j) (o.x j),show 0 < X from m.x]
      · linarith [show 0 < Y from m.y]
      · intro j; linarith [abs_sub_le (q.c j) (o.c j) (p.c j),ip.2.2 j,iq.2.2 j,abs_sub_comm (p.c j) (o.c j),show 0 < Z from m.c]
    simp [F,bel]
  have main := overlap r R pos a b (E := S) Subset.rfl (T := S) Subset.rfl
    (fun _ _ _ h _ => h) F (by intros; unfold F; split <;> norm_num) hit
  have sum : (∑ p ∈ S, ∑ q ∈ S, F p q) ≤ S.card * mass S X Y Z := by
    simpa using sum_le_card_nsmul S (fun p => ∑ q ∈ S, F p q) (mass S X Y Z)
      (fun p _ => by simpa [F,count] using count_le S X Y Z p)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<S.card by exact_mod_cast card_pos.mpr ne)
  rw [← mul_assoc, mul_left_comm (S.card:ℝ) (_*_) (mass S _ _ _)]
  exact main.trans (mul_le_mul_of_nonneg_left sum (mul_nonneg (sq_nonneg _) (mass_nonneg ..)))

#print axioms overlap
#print axioms submass
end
end ObjectiveTransport.Triple.CPZProof
