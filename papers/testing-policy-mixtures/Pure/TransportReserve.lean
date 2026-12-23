import Pure.TransportSlots

/-! Equal finite reserves. Swap the two independent bits at each address
before disclosing the occupied addresses. The observable may depend on any
fixed removal schedule, and on the entire uncolored tape. -/
namespace TransportGame.Pool.Reserve
open Finset Crossing Threshold Function
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

abbrev Grid (D : Type) (n : ℕ) := D → Word n

def law (p : D → Fin n → ℝ) := joint (fun a => Slots.mass (p a))

def clean (w h : Grid D n) := ∀ a i, ¬ (w a i = true ∧ h a i = true)

def join (w h : Grid D n) : Grid D n := fun a i => w a i || h a i

def mask (x c : Word n) : Word n := fun i => x i && c i

def fair (n : ℕ) := Slots.mass (fun _ : Fin n => 1/2)

def thin (x : Word n) (g : ℝ → ℝ) := avg (fair n) (fun c => g (Slots.count (mask x c)))

def deletion (x : Word n) (g : ℝ → ℝ) :=
  ∑ i : Fin n, if x i then thin (update x i false) g else 0

theorem fair_mem : fair n ∈ stdSimplex ℝ _ := Slots.valid_mass fun _ => by constructor <;> norm_num

theorem fair_eq (c d : Word n) : fair n c = fair n d := by
  unfold fair Slots.mass joint; refine prod_congr rfl fun i _ => ?_
  simp only [bit]; split <;> split <;> norm_num

private theorem commute {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (q : B → ℝ) (f : A → B → ℝ) :
    avg p (fun a => avg q (f a)) = avg q (fun b => avg p (fun a => f a b)) := by
  simp only [avg,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

private def pick (c w h : Grid D n) : Grid D n := fun a i => if c a i then w a i else h a i

private def shuffle (c : Grid D n) : Grid D n × Grid D n ≃ Grid D n × Grid D n :=
  Function.Involutive.toPerm (fun z => (pick c z.1 z.2, pick c z.2 z.1)) (by
    intro z; ext a i <;> simp only [pick] <;> cases c a i <;> rfl)

private theorem swapped (p : D → Fin n → ℝ) (c : Grid D n) (f : Grid D n → Grid D n → ℝ) :
    avg (law p) (fun w => avg (law p) (f w)) =
    avg (law p) (fun w => avg (law p) (fun h => f (pick c w h) (pick c h w))) := by
  rw [← pair_avg (law p) (law p) (fun z => f z.1 z.2),
    ← pair_avg (law p) (law p) (fun z => f (pick c z.1 z.2) (pick c z.2 z.1))]
  symm; refine Fintype.sum_equiv (shuffle c) _ _ fun z => ?_
  change _ = pair (law p) (law p) (pick c z.1 z.2,pick c z.2 z.1) * f (pick c z.1 z.2) (pick c z.2 z.1)
  congr 1; simp only [pair,law,Slots.mass,joint,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => prod_congr rfl fun i _ => ?_
  simp only [pick]; cases c a i <;> simp [mul_comm]

private def align (h : Grid D n) : Grid D n ≃ Grid D n :=
  Function.Involutive.toPerm (fun c a i => if h a i then c a i else !(c a i)) (by
    intro c; funext a i; by_cases e : h a i = true <;> simp [e])

theorem recolor (p : D → Fin n → ℝ) (f : Grid D n → Grid D n → Grid D n → ℝ) :
    avg (law p) (fun w => avg (law p) (fun h => if clean w h then f (join w h) w h else 0)) =
    avg (law p) (fun w => avg (law p) (fun h => if clean w h then
      avg (joint (fun _ : D => fair n)) (fun c => f (join w h)
        (fun a => mask (join w h a) (fun i => !(c a i))) (fun a => mask (join w h a) (c a))) else 0)) := by
  let F := fun w h => if clean w h then f (join w h) w h else 0
  let q := joint (fun _ : D => fair n)
  have v : q ∈ stdSimplex ℝ _ := joint_mem fun _ => fair_mem
  calc
    _ = avg q (fun c => avg (law p) (fun w => avg (law p) (fun h => F (pick c w h) (pick c h w)))) := by
      simp_rw [← swapped p _ F]; exact (avg_const v _).symm
    _ = _ := by
      rw [commute q (law p)]
      refine sum_congr rfl fun w _ => congrArg (_ * ·) ?_
      dsimp only
      rw [commute q (law p) (fun c h => F (pick c w h) (pick c h w))]
      refine sum_congr rfl fun h _ => congrArg (_ * ·) ?_
      have e (c : Grid D n) : clean (pick c w h) (pick c h w) ↔ clean w h := by
        unfold clean; apply forall_congr'; intro a; apply forall_congr'; intro i
        simp only [pick]; cases c a i <;> simp [and_comm]
      simp only [F,e]; by_cases ok : clean w h
      · simp only [if_pos ok]; refine Fintype.sum_equiv (align h) _ _ fun c => ?_
        have E : q c = q (align h c) := prod_congr rfl fun _ _ => fair_eq _ _
        rw [E]; dsimp only; congr 2
        · funext a i; simp only [join,pick]; cases c a i <;> simp [Bool.or_comm]
        · funext a i; have := ok a i
          change (if c a i then w a i else h a i) = ((w a i || h a i) && !(if h a i then c a i else !(c a i)))
          generalize w a i = u, h a i = v at this ⊢; cases u <;> cases v <;> cases c a i <;> simp_all
        · funext a i; have := ok a i
          change (if c a i then h a i else w a i) = ((w a i || h a i) && (if h a i then c a i else !(c a i)))
          generalize w a i = u, h a i = v at this ⊢; cases u <;> cases v <;> cases c a i <;> simp_all
      · simp only [if_neg ok,avg_const v]

private def flipAt (i : Fin n) : Word n ≃ Word n :=
  Function.Involutive.toPerm (fun c => update c i (!(c i))) (by
    intro c; funext j; by_cases e : j = i <;> simp [e])

theorem one_delete (x : Word n) (g : ℝ → ℝ) (i : Fin n) :
    avg (fair n) (fun c => 2 * hit true (mask x (fun j => !(c j)) i) * g (Slots.count (mask x c))) =
      if x i then thin (update x i false) g else 0 := by
  by_cases hx : x i = true
  · rw [if_pos hx]
    let f := fun c : Word n => hit true (mask x (fun j => !(c j)) i) * g (Slots.count (mask x c))
    have flip : avg (fair n) f = avg (fair n) (fun c => f (flipAt i c)) := by
      symm; exact Fintype.sum_equiv (flipAt i) _ _ fun c => congrArg (· * f (flipAt i c)) (fair_eq _ _)
    have eq (c : Word n) : f c + f (flipAt i c) = g (Slots.count (mask (update x i false) c)) := by
      unfold f
      change _ + hit true (mask x (fun j => !((update c i (!(c i))) j)) i) * _ = _
      by_cases h : c i = true
      · have eq : mask x (flipAt i c) = mask (update x i false) c := by
          change mask x (update c i (!(c i))) = _; funext j; by_cases v : j = i <;> simp [mask,v,h]
        rw [eq]; simp [mask,hit,hx,h]
      · have eq : mask x c = mask (update x i false) c := by funext j; by_cases v : j = i <;> simp [mask,v,h]
        rw [eq]; simp [mask,hit,hx,h]
    simp only [mul_assoc]; rw [avg_scale]
    change 2 * avg (fair n) f = _
    rw [two_mul]
    conv_lhs => rhs; rw [flip]
    unfold thin; simp_rw [← eq]; simp [avg,mul_add,sum_add_distrib]
  · simp [hx,mask,hit,avg]

theorem thin_score (x : Word n) (g : ℝ → ℝ) (t : ℝ) :
    avg (fair n) (fun c => (t-2*Slots.count (mask x (fun j => !(c j)))) * g (Slots.count (mask x c))) =
      t * thin x g - deletion x g := by
  simp only [Slots.count,hits,mul_sum,sub_mul,sum_mul]
  simp only [avg,mul_sub,sum_sub_distrib]
  unfold deletion thin
  congr 1
  · simp only [avg,mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
  · simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => one_delete x g i

theorem drift (p : D → Fin n → ℝ) (B : Grid D n → ℝ) (t : D → ℝ) (g : D → ℝ → ℝ) :
    avg (law p) (fun w => avg (law p) (fun h => if clean w h then B (join w h) *
      ∑ a, (t a - 2*Slots.count (w a)) * g a (Slots.count (h a)) else 0)) =
    avg (law p) (fun w => avg (law p) (fun h => if clean w h then B (join w h) *
      ∑ a, (t a * thin (join w h a) (g a) - deletion (join w h a) (g a)) else 0)) := by
  rw [recolor p (fun x w h => B x * ∑ a, (t a - 2*Slots.count (w a)) * g a (Slots.count (h a)))]
  refine sum_congr rfl fun w _ => congrArg (_ * ·) (sum_congr rfl fun h _ => congrArg (_ * ·) ?_)
  dsimp only; split
  · rw [avg_scale,avg_sum]; congr 1; refine sum_congr rfl fun a _ => ?_
    rw [marginal (fun _ : D => fair_mem (n:=n)) a (fun c => (t a - 2*Slots.count (mask (join w h a) (fun j => !(c j)))) * g a (Slots.count (mask (join w h a) c)))]
    exact thin_score ..
  · rfl

variable {p : D → Fin n → ℝ} (v : ∀ a i, p a i ∈ Set.Icc (0:ℝ) 1)
include v

theorem law_mem : law p ∈ stdSimplex ℝ _ := joint_mem fun a => Slots.valid_mass (v a)

theorem slot_hit (a : D) (i : Fin n) : avg (law p) (fun w => hit true (w a i)) = p a i := by
  rw [law,marginal (fun a => Slots.valid_mass (v a)) a (fun x => hit true (x i)),Slots.mass,
    marginal (fun j => valid (v a j)) i (hit true)]
  simp [avg,hit,bit]

theorem doubles : avg (law p) (fun w => avg (law p) (fun h => if clean w h then 0 else 1)) ≤
    ∑ a, ∑ i, p a i ^ 2 := by
  let f := fun (w h : Grid D n) a i => hit true (w a i) * hit true (h a i)
  have pos (w h : Grid D n) (a : D) (i : Fin n) : 0 ≤ f w h a i := by
    unfold f hit; split_ifs <;> norm_num
  have major (w h : Grid D n) : (if clean w h then (0:ℝ) else 1) ≤ ∑ a, ∑ i, f w h a i := by
    split
    · exact sum_nonneg fun a _ => sum_nonneg fun i _ => pos w h a i
    · rename_i bad; unfold clean at bad; push Not at bad
      obtain ⟨a,i,hw,hh⟩ := bad
      apply le_trans _ (single_le_sum (f:=fun b => ∑ j, f w h b j) (fun b _ => sum_nonneg fun j _ => pos w h b j) (mem_univ a))
      apply le_trans _ (single_le_sum (f:=f w h a) (fun j _ => pos w h a j) (mem_univ i))
      simp [f,hit,hw,hh]
  refine (avg_le (law_mem v) fun w => avg_le (law_mem v) (major w)).trans_eq ?_
  simp only [avg_sum,f,avg_scale,slot_hit v]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [sq,← slot_hit v a i]; simp only [avg,← mul_assoc,← sum_mul]

omit v in
def rates (M H : ℕ) (y : D → ℝ) (a : D) (_ : Fin (M*H)) := y a / (2*(M:ℝ)^2)

omit v [DecidableEq D] in
theorem valid_rates {M : ℕ} (hM : 1 ≤ (M:ℝ)) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D)
    (H : ℕ) (a : D) (i : Fin (M*H)) : rates M H y a i ∈ Set.Icc (0:ℝ) 1 := by
  have h := single_le_sum (f:=y) (fun b _ => hy.1 b) (mem_univ a); rw [hy.2] at h
  exact ⟨div_nonneg (hy.1 a) (by positivity), (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

omit v in
theorem double_budget {M : ℕ} (hM : 1 ≤ (M:ℝ)) {y : D → ℝ} (hy : y ∈ stdSimplex ℝ D) (H : ℕ) :
    let μ := law (rates M H y)
    avg μ (fun w => avg μ (fun h => if clean w h then 0 else 1)) ≤ (H:ℝ) / (4*(M:ℝ)^3) := by
  refine (doubles (valid_rates hM hy H)).trans ?_
  have s : ∑ a, y a ^ 2 ≤ 1 := by
    apply le_trans _ hy.2.le
    refine sum_le_sum fun a _ => ?_
    have h := single_le_sum (f:=y) (fun b _ => hy.1 b) (mem_univ a); rw [hy.2] at h
    exact sq_le (hy.1 a) h
  simp only [rates,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,← mul_sum,← sum_div,Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s (sq_nonneg _)) (by positivity))
  field_simp; ring_nf; exact le_rfl

#print axioms recolor
#print axioms drift
#print axioms double_budget
end
end TransportGame.Pool.Reserve
