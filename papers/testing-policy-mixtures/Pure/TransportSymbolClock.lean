import Pure.TransportIndependent

/-! Adaptive symbol clocks. The newest observation is at the front. -/
namespace TransportGame.Pool.Clock
open Finset
open scoped Classical
noncomputable section
abbrev History (G D : Type) := List (Option (G × D))
abbrev Tape (D : Type) (M H : ℕ) := D × Fin (M*H) → Bool
variable {G D : Type} [Fintype G] [Fintype D]
variable (M : ℕ) (P : G → D → ℝ) (p : History G D → G → ℝ)

def exposure (p : History G D → G → ℝ) : History G D → G → ℝ
  | [], _ => 0
  | _ :: h, g => exposure p h g + p h g

def mix (h : History G D) (a : D) := ∑ g, p h g * P g a

def level (h : History G D) (a : D) := (M:ℝ) * ∑ g, exposure p h g * P g a

def cursor (h : History G D) (a : D) := ⌊level M P p h a⌋₊

def ticks (h : History G D) (a : D) := cursor M P p (none :: h) a - cursor M P p h a

omit [Fintype D] in
theorem advance (h : History G D) (o : Option (G × D)) (a : D) :
    level M P p (o::h) a = level M P p h a + M * mix P p h a := by
  simp [level,exposure,add_mul,sum_add_distrib,mul_add,mix]

variable {P p} (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
include hp hP

theorem mix_mem (h : History G D) : mix P p h ∈ stdSimplex ℝ D := by
  refine ⟨fun a => sum_nonneg fun g _ => mul_nonneg ((hp h).1 g) ((hP g).1 a),?_⟩
  unfold mix; rw [sum_comm]; simp only [← mul_sum,(hP _).2,mul_one,(hp h).2]

theorem level_bounds (h : History G D) (a : D) :
    0 ≤ level M P p h a ∧ level M P p h a ≤ (M:ℝ)*h.length := by
  induction h with
  | nil => simp [level,exposure]
  | cons o h ih =>
    have e := mix_mem hp hP h
    have u := single_le_sum (f := mix P p h) (fun i _ => e.1 i) (mem_univ a)
    rw [e.2] at u
    rw [advance,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact ⟨add_nonneg ih.1 (mul_nonneg (by positivity) (e.1 a)),add_le_add ih.2 (mul_le_of_le_one_right (by positivity) u)⟩

theorem tick_spec (h : History G D) (o : Option (G × D)) (a : D) :
    cursor M P p (o::h) a = cursor M P p h a + ticks M P p h a ∧
    |(ticks M P p h a:ℝ) - M * mix P p h a| ≤ 1 := by
  have i := (level_bounds M hp hP h a).1
  have j := (level_bounds M hp hP (none::h) a).1
  have l : cursor M P p h a ≤ cursor M P p (none::h) a := by
    apply Nat.floor_mono; rw [advance]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((mix_mem hp hP h).1 a))
  constructor
  · rw [ticks,Nat.add_sub_of_le l]; simp only [cursor,advance]
  rw [ticks,Nat.cast_sub l,cursor,cursor,abs_le]
  have k := Nat.floor_le j
  have r := Nat.lt_floor_add_one (level M P p (none::h) a)
  rw [advance] at k r ⊢
  constructor <;> linarith [Nat.floor_le i,Nat.lt_floor_add_one (level M P p h a)]

omit hp hP in
def count (M : ℕ) (P : G → D → ℝ) (p : History G D → G → ℝ) (h : History G D) := ∑ a, ticks M P p h a

theorem count_bound (h : History G D) :
    (count M P p h : ℝ) ≤ M + (Fintype.card D:ℝ) := by
  unfold count; rw [Nat.cast_sum]
  calc
    _ ≤ ∑ a, ((M:ℝ)*mix P p h a + 1) := sum_le_sum fun a _ => by
      linarith [(abs_le.mp (tick_spec M hp hP h none a).2).2]
    _ = _ := by rw [sum_add_distrib,← mul_sum,(mix_mem hp hP h).2]; simp

omit hp hP in
theorem quiet {n : ℕ} (hm : 1 ≤ (M:ℝ)) :
    1 - n / (M:ℝ)^2 ≤ (1 - 1/(M:ℝ)^2)^n := by
  have e : 1/(M:ℝ)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [sub_eq_add_neg (1:ℝ) (1/(M:ℝ)^2)]
  apply le_trans _ (one_add_mul_le_pow (a := -(1/(M:ℝ)^2)) (by linarith) n)
  exact le_of_eq (by ring)

theorem single_bound (h : History G D) (a : D) (hm : 1 ≤ (M:ℝ))
    (hd : (Fintype.card D:ℝ) ≤ M) :
    mix P p h a / M - (1 + 2 * mix P p h a) / (M:ℝ)^2 ≤
    ticks M P p h a / (M:ℝ)^2 * (1 - 1/(M:ℝ)^2)^(count M P p h - 1) := by
  have q := (mix_mem hp hP h).1 a
  have j := (abs_le.mp (tick_spec M hp hP h none a).2).1
  have u : ((count M P p h - 1:ℕ):ℝ) ≤ 2*M := by
    have l : ((count M P p h - 1:ℕ):ℝ) ≤ (count M P p h:ℝ) := by exact_mod_cast Nat.sub_le _ _
    linarith [count_bound M hp hP h]
  have r : 1 - 2/(M:ℝ) ≤ (1 - 1/(M:ℝ)^2)^(count M P p h - 1) := by
    apply le_trans _ (quiet M hm); field_simp; linarith
  have z : 0 ≤ 1 - 1/(M:ℝ)^2 := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have t := mul_le_mul_of_nonneg_right (show M * mix P p h a - 1 ≤ (ticks M P p h a:ℝ) by linarith) (pow_nonneg z (count M P p h - 1))
  apply le_trans _ t
  have v := mul_le_mul_of_nonneg_left r (mul_nonneg (Nat.cast_nonneg M) q)
  have b := pow_le_one₀ z (show 1 - 1/(M:ℝ)^2 ≤ 1 by simp) (n := count M P p h - 1)
  field_simp at v b ⊢
  nlinarith

omit hp hP
variable (P p)

def label (h : History G D) (a : D) (g : G) :=
  if mix P p h a = 0 then p h g else p h g * P g a / mix P p h a

def step (h : History G D) (f : Option (G × D) → ℝ) :=
  (1 - 1/(M:ℝ))*f none + ∑ a, mix P p h a / M * avg (label P p h a) (fun g => f (some (g,a)))

def physical (f : History G D → ℝ) : ℕ → History G D → ℝ
  | 0, h => f h
  | n+1, h => step M P p h (fun o => physical f n (o::h))

variable {P p}
include hp hP

theorem label_mem (h : History G D) (a : D) : label P p h a ∈ stdSimplex ℝ G := by
  by_cases e : mix P p h a = 0
  · rw [show label P p h a = p h by ext; simp [label,e]]; exact hp h
  refine ⟨fun g => by simp only [label,e,if_false]; exact div_nonneg (mul_nonneg ((hp h).1 g) ((hP g).1 a)) ((mix_mem hp hP h).1 a),?_⟩
  simp only [label,e,if_false,div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ e

theorem label_mass (h : History G D) (a : D) (g : G) :
    mix P p h a * label P p h a g = p h g * P g a := by
  unfold label; split
  · rename_i z
    have b := single_le_sum (f := fun i => p h i * P i a) (fun i _ => mul_nonneg ((hp h).1 i) ((hP i).1 a)) (mem_univ g)
    change _ ≤ mix P p h a at b
    rw [z]; linarith [mul_nonneg ((hp h).1 g) ((hP g).1 a)]
  · rename_i ne; field_simp

theorem physical_range (hm : 1 ≤ (M:ℝ)) (f : History G D → ℝ) (hf : ∀ h, f h ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (h : History G D) : physical M P p f n h ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing h with
  | zero => exact hf h
  | succ n ih =>
    rw [physical,step]
    have z := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hm)
    rw [div_one] at z
    have e := mix_mem hp hP h
    constructor
    · apply add_nonneg (mul_nonneg z (ih _).1); apply sum_nonneg; intro a _
      apply mul_nonneg (div_nonneg (e.1 a) (by positivity))
      exact sum_nonneg fun g _ => mul_nonneg ((label_mem hp hP h a).1 g) (ih _).1
    · apply le_trans (add_le_add (mul_le_of_le_one_right z (ih _).2) (sum_le_sum (g := fun a => mix P p h a / M) ?_))
      · simp only [div_eq_mul_inv,← sum_mul,e.2]; exact le_of_eq (by ring)
      intro a _; apply mul_le_of_le_one_right (div_nonneg (e.1 a) (by positivity))
      exact (avg_le (label_mem hp hP h a) (g := fun _ => 1) fun _ => (ih _).2).trans_eq (avg_const (label_mem hp hP h a) 1)

omit hp hP
variable (P p)
def oneHit (h : History G D) (a : D) :=
  ticks M P p h a / (M:ℝ)^2 * (1 - 1/(M:ℝ)^2)^(count M P p h - 1)

def goodStep (h : History G D) (f : Option (G × D) → ℝ) :=
  (1 - 1/(M:ℝ)^2)^count M P p h * f none + ∑ a, oneHit M P p h a * avg (label P p h a) (fun g => f (some (g,a)))

def good (f : History G D → ℝ) : ℕ → History G D → ℝ
  | 0, h => f h
  | n+1, h => goodStep M P p h (fun o => good f n (o::h))

variable {P p}
include hp hP

theorem transferStep (hm : 1 ≤ (M:ℝ)) (hd : (Fintype.card D:ℝ) ≤ M)
    (h : History G D) (f : Option (G × D) → ℝ) (hf : ∀ o, f o ∈ Set.Icc (0:ℝ) 1) :
    step M P p h f ≤ goodStep M P p h f + 2 * (Fintype.card D + 1:ℝ) / M^2 := by
  have z : 1 - 1/(M:ℝ) - (Fintype.card D:ℝ)/M^2 ≤ (1 - 1/(M:ℝ)^2)^count M P p h := by
    apply le_trans _ (quiet M hm); field_simp; linarith [count_bound M hp hP h]
  have s := mul_le_mul_of_nonneg_right z (hf none).1
  have t := mul_le_of_le_one_right (by positivity : 0 ≤ (Fintype.card D:ℝ)/M^2) (hf none).2
  let w := fun a => avg (label P p h a) (fun g => f (some (g,a)))
  have e : ∑ a, mix P p h a / M * w a ≤ ∑ a, (oneHit M P p h a * w a + (1 + 2 * mix P p h a) / (M:ℝ)^2) := by
    apply sum_le_sum; intro a _
    have b := label_mem hp hP h a
    have l : 0 ≤ w a := sum_nonneg fun g _ => mul_nonneg (b.1 g) (hf _).1
    have u : w a ≤ 1 := (avg_le b (g := fun _ => 1) fun _ => (hf _).2).trans_eq (avg_const b 1)
    have k := (mix_mem hp hP h).1 a
    have j := mul_le_mul_of_nonneg_right (single_bound M hp hP h a hm hd) l
    unfold oneHit; linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (1 + 2 * mix P p h a) / (M:ℝ)^2) u]
  rw [sum_add_distrib] at e
  have b : ∑ a, (1 + 2 * mix P p h a) / (M:ℝ)^2 = (Fintype.card D + 2:ℝ) / M^2 := by
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum,(mix_mem hp hP h).2]; simp
  rw [b] at e
  unfold step goodStep; unfold w at e; simp only [div_eq_mul_inv] at s t e ⊢; linarith

omit hp hP in
private theorem mass {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) (n : ℕ) :
    (1-x)^n + n*x*(1-x)^(n-1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
    have e : (1-x)^n ≤ (1-x)^(n-1) := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
    linarith [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (n:ℝ)*x)]

theorem shift (hm : 1 ≤ (M:ℝ)) (h : History G D) (f g : Option (G × D) → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (b : ∀ o, f o ≤ g o + c) :
    goodStep M P p h f ≤ goodStep M P p h g + c := by
  have z : 1/(M:ℝ)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have r := sub_nonneg.mpr z
  have k : (1 - 1/(M:ℝ)^2)^count M P p h + ∑ a, oneHit M P p h a ≤ 1 := by
    simp only [oneHit,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,one_mul]
    simpa [div_eq_mul_inv,count] using mass (by positivity : 0 ≤ 1/(M:ℝ)^2) z (count M P p h)
  let A := fun (v : Option (G × D) → ℝ) a => avg (label P p h a) (fun i => v (some (i,a)))
  have s : ∑ a, oneHit M P p h a * A f a ≤ ∑ a, oneHit M P p h a * (A g a + c) := by
    apply sum_le_sum; intro a _; apply mul_le_mul_of_nonneg_left _ (by unfold oneHit; positivity)
    have t := label_mem hp hP h a
    refine (avg_le t (g := fun i => g (some (i,a)) + c) (fun i => b _)).trans_eq ?_
    unfold A avg; simp only [mul_add,sum_add_distrib,← sum_mul,t.2,one_mul]
  simp only [mul_add,sum_add_distrib,← sum_mul,A] at s
  unfold goodStep
  linarith [mul_le_mul_of_nonneg_right k hc,mul_le_mul_of_nonneg_left (b none) (pow_nonneg r (count M P p h))]

theorem transfer (hm : 1 ≤ (M:ℝ)) (hd : (Fintype.card D:ℝ) ≤ M)
    (f : History G D → ℝ) (hf : ∀ h, f h ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (h : History G D) :
    physical M P p f n h ≤ good M P p f n h + n*(2 * (Fintype.card D + 1:ℝ) / M^2) := by
  induction n generalizing h with
  | zero => simp [physical,good]
  | succ n ih =>
    rw [physical,good,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (transferStep M hp hP hm hd h _ (fun o => physical_range M hp hP hm f hf n (o::h))).trans
      (add_le_add_left (shift M hp hP hm h _ _ _ (by positivity) (fun o => ih (o::h))) _)

omit hp hP
abbrev Cell (D : Type) (M H : ℕ) := D × Fin (M*H)
variable {H : ℕ}
def coin (_ : Cell D M H) (b : Bool) := if b then 1/(M:ℝ)^2 else 1-1/(M:ℝ)^2

def cyl {I : Type} (s : Finset I) (v : I → Bool) (u : I → Bool) : ℝ :=
  ∏ i ∈ s, if u i = v i then (1:ℝ) else 0

theorem factor {I : Type} [Fintype I] [DecidableEq I] (w : I → Bool → ℝ) (hw : ∀ i, w i ∈ stdSimplex ℝ Bool)
    (s : Finset I) (v : I → Bool) : avg (joint w) (cyl s v) = ∏ i ∈ s, w i (v i) := by
  let f := fun i b => if i ∈ s then (if b = v i then (1:ℝ) else 0) else 1
  have a : cyl s v = fun u => ∏ i, f i (u i) := by
    ext u; simp [cyl,f]
  rw [a,independent w f]
  have b : ∀ i, avg (w i) (f i) = if i ∈ s then w i (v i) else 1 := by
    intro i; by_cases e : i ∈ s
    · simp [avg,f,e]
    · simp only [f,e,if_false]; exact avg_const (hw i) 1
  simp only [b,← Finset.prod_filter]; simp

theorem factor_union {I : Type} [Fintype I] [DecidableEq I] (w : I → Bool → ℝ)
    (s t : Finset I) (d : Disjoint s t) (v u : I → Bool) (F : (I → Bool) → ℝ) (c : ℝ)
    (b : ∀ y, avg (joint w) (fun x => cyl (s ∪ t) y x * F x) = (∏ i ∈ s ∪ t, w i (y i)) * c) :
    avg (joint w) (fun x => cyl s v x * (cyl t u x * F x)) =
      (∏ i ∈ s, w i (v i)) * ((∏ i ∈ t, w i (u i)) * c) := by
  let y := fun i => if i ∈ s then v i else u i
  have join (r : I → Bool → ℝ) : (∏ i ∈ s ∪ t, r i (y i)) = (∏ i ∈ s, r i (v i)) * ∏ i ∈ t, r i (u i) := by
    rw [prod_union d]; congr 1
    · exact prod_congr rfl fun i hi => by simp [y,hi]
    · exact prod_congr rfl fun i hi => by simp [y,disjoint_left.mp d.symm hi]
  have a (x : I → Bool) : cyl (s ∪ t) y x = cyl s v x * cyl t u x := join (fun i b => if x i = b then 1 else 0)
  simpa only [a,join w,mul_assoc] using b y

variable (P p)
def block (H : ℕ) (h : History G D) : Finset (Cell D M H) :=
  univ.filter fun i => cursor M P p h i.1 ≤ i.2.val ∧ i.2.val < cursor M P p (none::h) i.1

def singleton {M : ℕ} (i j : Cell D M H) : Bool := decide (j = i)

def reveal (H : ℕ) (f : History G D → ℝ) : ℕ → History G D → Tape D M H → ℝ
  | 0, h, _ => f h
  | n+1, h, x =>
    let s := block M P p H h
    cyl s (fun _ => false) x * reveal H f n (none::h) x +
      ∑ i ∈ s, avg (label P p h i.1) fun g => cyl s (singleton i) x * reveal H f n (some (g,i.1)::h) x

variable {P p}
include hp hP in
theorem block_sum (h : History G D) (e : h.length < H) (f : D → ℝ) :
    ∑ i ∈ block M P p H h, f i.1 = ∑ a, ticks M P p h a * f a := by
  rw [block,sum_filter,Fintype.sum_prod_type]; apply sum_congr rfl; intro a _
  simp only [← sum_filter,sum_const,nsmul_eq_mul]
  have lim : cursor M P p (none::h) a ≤ M*H := by
    have u := (level_bounds M hp hP (none::h) a).2
    apply Nat.floor_le_of_le; push_cast; exact u.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast e : (((none : Option (G × D))::h).length:ℝ) ≤ H) (by positivity))
  have b : (univ.filter fun j : Fin (M*H) => cursor M P p h a ≤ j.val ∧ j.val < cursor M P p (none::h) a).card = ticks M P p h a := by
    unfold ticks; rw [← Nat.card_Ico]
    apply card_bij (fun i _ => i.val)
    · simp
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj; exact ⟨⟨j,lt_of_lt_of_le (mem_Ico.mp hj).2 lim⟩,mem_filter.mpr ⟨mem_univ _,mem_Ico.mp hj⟩,rfl⟩
  rw [b]

omit [Fintype G] [Fintype D] in
theorem singleton_prod (s : Finset (Cell D M H)) {i : Cell D M H} (hi : i ∈ s) :
    (∏ j ∈ s, coin M j (singleton i j)) = 1/(M:ℝ)^2 * (1 - 1/(M:ℝ)^2)^(s.card-1) := by
  rw [← mul_prod_erase s _ hi,← card_erase_of_mem hi,← prod_const]
  congr 1
  · simp [coin,singleton]
  · apply prod_congr rfl; intro j hj; simp [coin,singleton,(mem_erase.mp hj).1]

omit [Fintype D] in
theorem coin_mem (hm : 1 ≤ (M:ℝ)) (i : Cell D M H) : coin M i ∈ stdSimplex ℝ Bool := by
  constructor
  · intro b; cases b <;> simp only [coin,Bool.false_eq_true,if_false,if_true]
    · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    · positivity
  · rw [Fintype.sum_bool]; simp [coin]

private theorem expandAvg {X I : Type} [Fintype X] (w v f : X → ℝ) (s : Finset I)
    (l : I → G → ℝ) (r : I → G → X → ℝ) :
    avg w (fun x => v x * (f x + ∑ i ∈ s, avg (l i) (fun g => r i g x))) =
    avg w (fun x => v x * f x) + ∑ i ∈ s, avg (l i) (fun g => avg w (fun x => v x * r i g x)) := by
  simp only [avg,mul_add,mul_sum,sum_add_distrib]
  congr 1; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
  apply sum_congr rfl; intro g _; apply sum_congr rfl; intros; ring

include hp hP in
theorem cylinder (hm : 1 ≤ (M:ℝ)) (f : History G D → ℝ) (n : ℕ) (h : History G D)
    (e : h.length + n ≤ H) (s : Finset (Cell D M H)) (v : Tape D M H)
    (past : ∀ i ∈ s, i.2.val < cursor M P p h i.1) :
    avg (joint (coin M)) (fun x => cyl s v x * reveal M P p H f n h x) =
    (∏ i ∈ s, coin M i (v i)) * good M P p f n h := by
  induction n generalizing h s v with
  | zero =>
    simp only [reveal,good,avg,← mul_assoc,← sum_mul]
    rw [← avg]; exact congrArg (· * f h) (factor _ (coin_mem M hm) s v)
  | succ n ih =>
    let t := block M P p H h
    have d : Disjoint s t := disjoint_left.mpr fun i hi hj => (past i hi).not_ge (mem_filter.mp hj).2.1
    have b (o : Option (G × D)) (u : Tape D M H) := factor_union (coin M) s t d v u
      (reveal M P p H f n (o::h)) (good M P p f n (o::h)) (fun y => ih (o::h) (by simp; omega) (s ∪ t) y (by
        intro i hi; rw [(tick_spec M hp hP h o i.1).1]; rcases mem_union.mp hi with hi|hi
        · exact lt_of_lt_of_le (past i hi) (Nat.le_add_right ..)
        · rw [← (tick_spec M hp hP h none i.1).1]; exact (mem_filter.mp hi).2.2))
    have ct : t.card = count M P p h := by
      have z := block_sum M hp hP h (show h.length < H by omega) (fun _ => 1)
      simpa [count,t,← Nat.cast_sum] using z
    rw [good,goodStep]; simp only [reveal]
    rw [expandAvg (joint (coin M)) (cyl s v) _ t (fun i => label P p h i.1)
      (fun i g x => cyl t (singleton i) x * reveal M P p H f n (some (g,i.1)::h) x)]
    rw [mul_add]; congr 1
    · rw [b none (fun _ => false)]; simp [coin,ct]
    · let a := fun j => (1/(M:ℝ)^2 * (1 - 1/(M:ℝ)^2)^(count M P p h - 1)) * avg (label P p h j) (fun g => good M P p f n (some (g,j)::h))
      have k := block_sum M hp hP h (show h.length < H by omega) a
      have l (j : D) : (ticks M P p h j:ℝ)*a j = oneHit M P p h j * avg (label P p h j) (fun g => good M P p f n (some (g,j)::h)) := by unfold a oneHit; ring
      simp only [l] at k
      rw [← k,mul_sum]; apply sum_congr rfl; intro i hi
      simp only [b,singleton_prod M t hi,ct,avg_scale,a]

include hp hP in
theorem simulation (hm : 1 ≤ (M:ℝ)) (hd : (Fintype.card D:ℝ) ≤ M)
    (f : History G D → ℝ) (hf : ∀ h, f h ∈ Set.Icc (0:ℝ) 1) (T : ℕ) :
    physical M P p f (M*T) [] ≤ avg (joint (coin M)) (reveal M P p (M*T) f (M*T) []) +
      2*(Fintype.card D + 1:ℝ)*T/M := by
  have b := cylinder M hp hP hm f (M*T) [] (H := M*T) (by simp) ∅ (fun _ => false) (by simp)
  simp [cyl] at b
  rw [b]; apply (transfer M hp hP hm hd f hf (M*T) []).trans_eq
  push_cast; field_simp

#print axioms simulation
end
end TransportGame.Pool.Clock
