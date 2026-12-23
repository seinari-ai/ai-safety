import Pure.UniversalPrior.Hellinger

/-! One primitive recursive sequence of nonnegative rationals, converging
pointwise with no given rate. Nonnegative differences use truncated subtraction. -/
namespace UniversalPrior.Oracle
open Filter Primrec Finset Real
open scoped Topology Classical
variable {X : Type} [Primcodable X] {f g : X → ℝ}

def LimitReal (f : X → ℝ) : Prop :=
  ∃ a : X × ℕ → ℕ × ℕ, Primrec a ∧ ∀ x, Tendsto (fun n => val (a (x,n))) atTop (𝓝 (f x))

private noncomputable def best (a : X × ℕ → ℕ × ℕ) (x : X) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (a (x,0))
    (fun i t => if val t ≤ val (a (x,i+1)) then a (x,i+1) else t) n

theorem lower_sequence (h : Lower f) : ∃ a : X × ℕ → ℕ × ℕ, Primrec a ∧ ∀ x,
    (∀ n, val (a (x,n)) ≤ f x) ∧ Tendsto (fun n => val (a (x,n))) atTop (𝓝 (f x)) := by
  obtain ⟨a,ha,hle,hlt⟩ := h
  have hn := ha.comp (fst.pair (succ.comp (fst.comp snd)) :
    Primrec (fun z : X × ℕ × (ℕ × ℕ) => (z.1,z.2.1+1)))
  refine ⟨fun z => best a z.1 z.2,nat_rec (g := fun x (t : ℕ × (ℕ × ℕ)) =>
    if val t.2 ≤ val (a (x,t.1+1)) then a (x,t.1+1) else t.2)
    (ha.comp (Primrec.id.pair (.const 0))) (Primrec.ite (prim_val_le.comp (snd.comp snd) hn) hn (snd.comp snd)),?_⟩
  intro x
  have he (n : ℕ) : val (best a x n) ≤ f x ∧ ∀ i ≤ n, val (a (x,i)) ≤ val (best a x n) := by
    induction n with
    | zero => exact ⟨hle _ _,fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; exact le_rfl⟩
    | succ n ih =>
      have e : best a x (n+1) = if val (best a x n) ≤ val (a (x,n+1)) then a (x,n+1) else best a x n := rfl
      rw [e]; split
      · rename_i h
        exact ⟨hle _ _,fun i hi => if h' : i=n+1 then by rw [h'] else (ih.2 i (by omega)).trans h⟩
      · rename_i h
        exact ⟨ih.1,fun i hi => if h' : i=n+1 then by rw [h']; exact le_of_not_ge h else ih.2 i (by omega)⟩
  refine ⟨fun n => (he n).1,?_⟩
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => Eventually.of_forall fun n => (he n).1.trans_lt hb⟩
  obtain ⟨i,hi⟩ := hlt x b hb
  exact eventually_atTop.mpr ⟨i,fun n hn => hi.trans_le ((he n).2 i hn)⟩

theorem LimitReal.lower (h : Lower f) : LimitReal f := by
  obtain ⟨a,ha,ht⟩ := lower_sequence h
  exact ⟨a,ha,fun x => (ht x).2⟩

theorem LimitReal.code {c : X → ℕ × ℕ} (hc : Primrec c) : LimitReal (fun x => val (c x)) :=
  ⟨_,hc.comp fst,fun _ => tendsto_const_nhds⟩

theorem LimitReal.comp {Y : Type} [Primcodable Y] {w : Y → X} (h : LimitReal f) (hw : Primrec w) :
    LimitReal (fun y => f (w y)) := by
  obtain ⟨a,ha,ht⟩ := h
  exact ⟨_,ha.comp ((hw.comp fst).pair snd),fun _ => ht _⟩

theorem LimitReal.add (h : LimitReal f) (k : LimitReal g) : LimitReal (fun x => f x + g x) := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,hb,hu⟩ := k
  exact ⟨_,prim_qadd.comp ha hb,fun x => by simp only [val_qadd]; exact (ht x).add (hu x)⟩

theorem LimitReal.mul (h : LimitReal f) (k : LimitReal g) : LimitReal (fun x => f x * g x) := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,hb,hu⟩ := k
  exact ⟨_,prim_qmul.comp ha hb,fun x => by simp only [val_qmul]; exact (ht x).mul (hu x)⟩

def qsub (a b : ℕ × ℕ) :=
  (a.1*(b.2+1)-b.1*(a.2+1), (qmul a b).2)

theorem val_qsub (a b) : val (qsub a b) = max (val a - val b) 0 := by
  have e : ((qmul a b).2 : ℝ) + 1 = (a.2 + 1 : ℝ) * (b.2 + 1 : ℝ) := by
    change ((a.2*(b.2+1)+b.2 : ℕ) : ℝ) + 1 = _; push_cast; ring
  simp only [val,qsub,e]
  by_cases h : b.1*(a.2+1) ≤ a.1*(b.2+1)
  · rw [max_eq_left (sub_nonneg.mpr ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h))),Nat.cast_sub h]
    push_cast; field_simp
  · have h' := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,zero_div,max_eq_right (sub_nonpos.mpr
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h')))]

theorem prim_qsub : Primrec₂ qsub := (nat_sub.comp (nat_mul.comp (fst.comp fst) (succ.comp (snd.comp snd)))
  (nat_mul.comp (fst.comp snd) (succ.comp (snd.comp fst)))).pair (snd.comp prim_qmul)

theorem LimitReal.sub (h : LimitReal f) (k : LimitReal g) (hle : ∀ x, g x ≤ f x) :
    LimitReal (fun x => f x - g x) := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,hb,hu⟩ := k
  refine ⟨_,prim_qsub.comp ha hb,fun x => ?_⟩
  simp only [val_qsub]
  simpa only [max_eq_left (sub_nonneg.mpr (hle x))] using ((ht x).sub (hu x)).max
    (tendsto_const_nhds (x := (0:ℝ)))

theorem LimitReal.div (h : LimitReal f) (k : LimitReal g) (hp : ∀ x, 0 < g x) :
    LimitReal (fun x => f x / g x) := by
  obtain ⟨b,hb,hu⟩ := k
  have hi : LimitReal (fun x => (g x)⁻¹) := by
    refine ⟨_,(succ.comp (snd.comp hb)).pair (nat_sub.comp (fst.comp hb) (.const 1)),fun x => ?_⟩
    apply ((hu x).inv₀ (hp x).ne').congr'
    filter_upwards [(hu x).eventually_const_lt (hp x)] with n hn
    have hpos : 1 ≤ (b (x,n)).1 := by
      by_contra! hz
      simp [val,show (b (x,n)).1 = 0 by omega] at hn
    simp [val,Nat.cast_sub hpos]
  simpa only [div_eq_mul_inv] using h.mul hi

private def qroot (a : ℕ × ℕ) (n : ℕ) :=
  (Nat.sqrt (a.1*(a.2+1)*(n+1)^2),a.2*(n+1)+n)

private theorem root_bounds (a n) :
    val (qroot a n) ≤ √(val a) ∧ √(val a) ≤ val (qroot a n) + 1/((n:ℝ)+1) := by
  let k := a.1*(a.2+1)*(n+1)^2
  have he : ((a.2*(n+1)+n : ℕ):ℝ)+1 = (a.2+1:ℝ)*(n+1:ℝ) := by push_cast; ring
  have h : (k.sqrt:ℝ)^2 ≤ (a.1:ℝ)*(a.2+1:ℝ)*(n+1:ℝ)^2 := by exact_mod_cast Nat.sqrt_le' k
  have u : (a.1:ℝ)*(a.2+1:ℝ)*(n+1:ℝ)^2 < ((k.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' k
  simp only [qroot,val,he]
  constructor
  · apply le_sqrt_of_sq_le
    rw [div_pow,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ a.2+1) using 1 ; ring
  · apply le_trans (b := ((k.sqrt:ℝ)+1)/((a.2+1:ℝ)*(n+1:ℝ)))
    · rw [sqrt_le_iff]; refine ⟨by positivity,?_⟩
      rw [div_pow,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_right u.le (by positivity : (0:ℝ) ≤ a.2+1) using 1 ; ring
    · rw [add_div]; exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) a.2,Nat.cast_nonneg (α := ℝ) n]))

theorem LimitReal.sqrt (h : LimitReal f) : LimitReal (fun x => √(f x)) := by
  obtain ⟨a,ha,ht⟩ := h
  have hr : Primrec₂ qroot := (nat_sqrt.comp (nat_mul.comp
    (nat_mul.comp (fst.comp fst) (succ.comp (snd.comp fst))) (nat_mul.comp (succ.comp snd) (succ.comp snd)))).pair
    (nat_add.comp (nat_mul.comp (snd.comp fst) (succ.comp snd)) snd) |>.of_eq (by simp [qroot,pow_two])
  refine ⟨_,hr.comp ha snd,fun x => ?_⟩
  have he := (ht x).sqrt.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at he
  exact he.squeeze (ht x).sqrt (fun n => sub_le_iff_le_add.mpr (root_bounds _ n).2) (fun n => (root_bounds _ n).1)

theorem LimitReal.past {s : Word → ℝ} (h : LimitReal s) : LimitReal (Hellinger.past s) := by
  obtain ⟨a,ha,ht⟩ := h
  let A (z : Word × ℕ) (m : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
    (fun i t => qadd t (a (z.1.take i,z.2))) m
  have hA : Primrec₂ A := nat_rec (g := fun (z : Word × ℕ) t => qadd t.2 (a (z.1.take t.1,z.2)))
    (.const (0,0)) (prim_qadd.comp (snd.comp snd) (ha.comp
      ((list_take.comp (fst.comp snd) (fst.comp fst)).pair (snd.comp fst))))
  have he (z m) : val (A z m) = ∑ i ∈ range m, val (a (z.1.take i,z.2)) := by
    induction m with
    | zero => simp [A,val]
    | succ n ih => rw [sum_range_succ,← ih,← val_qadd]
  refine ⟨_,hA.comp .id (list_length.comp fst),fun x => ?_⟩
  simp only [he,Hellinger.past]
  exact tendsto_finsetSum _ fun i _ => ht _

end UniversalPrior.Oracle
