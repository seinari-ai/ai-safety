import Pure.TransportLazy
import Pure.TransportRegret

/-! The goal policy ignores the live feedback tape. A quiet tick leaves the
policy unchanged and pays zero exponential charge. -/
namespace TransportGame.Pool.Physical
open Finset Real Mirror Crossing
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {n M T : ℕ} {η γ z : ℝ}
  {P : G → D → ℝ} {y : D → ℝ} {q : G → ℝ}

def loss (e : Aux D n) (h : Clock.History G D) (a : D) := (gradAt e a (values e h a)+1)/2

omit [Fintype G] [Fintype D] in
theorem loss_mem (e : Aux D n) (h : Clock.History G D) (a : D) : loss e h a ∈ Set.Icc (0:ℝ) 1 := by
  have r := abs_le.mp (grad_abs (cnt (e.ref a)) (values e h a))
  unfold loss gradAt; constructor <;> linarith

variable [Nonempty G]

def learn (η γ : ℝ) (e : Aux D n) : Clock.History G D → G → ℝ
  | [] => uniform
  | none::h => learn η γ e h
  | some (g,a)::h => Mirror.step η (learn η γ e h) (estimate γ (learn η γ e h) g (loss e h a))

omit [Fintype D] in
theorem learn_mem (η γ : ℝ) (e : Aux D n) (h : Clock.History G D) : interior (learn η γ e h) := by
  induction h with
  | nil => exact uniform_mem
  | cons o h ih => cases o with
    | none => exact ih
    | some i => exact step_mem _ _ _

omit [Fintype D] in
theorem learn_feedback (η γ : ℝ) (e : Aux D n) (feed : ℕ → D) :
    (learn η γ {e with feedback := feed} : Clock.History G D → G → ℝ) = learn η γ e := by
  ext h i; suffices a : (learn η γ {e with feedback := feed} h : G → ℝ) = learn η γ e h from congrFun a i
  induction h with
  | nil => rfl
  | cons o h ih => cases o <;> simp only [learn,ih,loss,gradAt,values]

def realized (e : Aux D n) (H : List (Visit G D)) : Visit G D → ℝ
  | none => 0
  | some (_,a,b) => loss e (erase H) a - loss e (erase H) b

omit [Fintype D] [Fintype G] [Nonempty G] in
theorem recorded (e : Aux D n) (feed : ℕ → D) (h : Clock.History G D) :
    total (gain {e with feedback := feed}) h = 2*total (realized e) (record feed h) := by
  induction h with
  | nil => simp [total,record]
  | cons o h ih => cases o <;> simp only [total,ih,record,realized,erase_record,gain,loss,gradAt,values] <;> ring

def fee (η γ : ℝ) (e : Aux D n) (q : G → ℝ) (H : List (Visit G D)) : Visit G D → ℝ
  | none => 0
  | some (g,a,b) => charge η γ (learn η γ e (erase H)) q g (loss e (erase H) a) - loss e (erase H) b

omit [Fintype D] in
theorem path (hq : q ∈ stdSimplex ℝ G) (he : 0 < η) (hg : 0 < γ) (e : Aux D n) (H : List (Visit G D)) :
    total (realized e) H ≤ 2*√(Fintype.card G:ℝ)/η + total (fee η γ e q) H := by
  refine telescope (V := fun H => Mirror.potential q (learn η γ e (erase H))) he (initial hq)
    (fun H => potential_nonneg hq (learn_mem _ _ _ _)) (fun H o => ?_) H
  cases o with
  | none => simp [fee,realized,erase,learn]
  | some i =>
    rcases i with ⟨g,a,b⟩
    simp only [realized,fee,erase,learn,sub_sub_sub_cancel_right]
    exact ix_update g (learn_mem _ _ _ _) Mirror.step (fun h => step_bound h hq he) hg (loss_mem _ _ _)

omit [Fintype G] [Nonempty G] in
private theorem live (hy : y ∈ stdSimplex ℝ D) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (L : D → ℝ) (hl : ∀ a, L a ∈ Set.Icc (0:ℝ) 1) :
    avg y (fun a => exp (t*(avg y L-L a))) ≤ exp (t^2) := by
  have b : avg y L ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · simpa only [avg_const hy] using avg_le hy (fun a => (hl a).1)
    · simpa only [avg_const hy] using avg_le hy (fun a => (hl a).2)
  have r (a : D) : exp (t*(avg y L-L a)) ≤ 1+t^2-t*L a+t*avg y L := by
    have k : |avg y L-L a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [b.1,b.2,(hl a).1,(hl a).2]
    have u : |t*(avg y L-L a)| ≤ t := by rw [abs_mul,abs_of_nonneg ht.1]; exact mul_le_of_le_one_right ht.1 k
    have v := (abs_le.mp (abs_exp_sub_one_sub_id_le (u.trans ht.2))).2
    nlinarith only [v,sq_le_sq.mpr (u.trans (le_abs_self t))]
  apply (avg_le hy r).trans
  apply le_trans _ (add_one_le_exp _)
  simp only [avg,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hy.2,one_mul]
  simp only [mul_left_comm (y _) t,← mul_sum]; exact le_of_eq (by ring)

def cost (G : Type) [Fintype G] (η γ : ℝ) := Fintype.card G*γ + η*√(Fintype.card G:ℝ) + γ/3

private theorem hit (hq : q ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (hy : y ∈ stdSimplex ℝ D) (fit : ∀ a, ∑ g, q g*P g a = y a)
    (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1) (e : Aux D n) (H : List (Visit G D)) :
    ∑ g, ∑ a, ∑ b, learn η γ e (erase H) g*P g a*y b*exp (γ/3*fee η γ e q H (some (g,a,b))) ≤
      exp (γ/3 * cost G η γ) := by
  let p := learn η γ e (erase H)
  let L := loss e (erase H)
  let w := fun i : G × D => p i.1*P i.1 i.2
  let m := fun g => avg (P g) L
  have hp : interior p := learn_mem _ _ _ _
  have hl : ∀ a, L a ∈ Set.Icc (0:ℝ) 1 := loss_mem _ _
  have hw : w ∈ stdSimplex ℝ _ := by
    refine ⟨fun i => mul_nonneg (hp.1.1 i.1) ((hP i.1).1 i.2),?_⟩
    simp only [w,Fintype.sum_prod_type,← mul_sum,(hP _).2,mul_one,hp.1.2]
  have hm (g : G) : m g ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · simpa only [avg_const (hP g)] using avg_le (hP g) (fun a => (hl a).1)
    · simpa only [avg_const (hP g)] using avg_le (hP g) (fun a => (hl a).2)
  have mom (f : G → ℝ) : ∑ i, w i*L i.2*f i.1 = ∑ g, p g*m g*f g := by
    simp only [w,m,avg,Fintype.sum_prod_type,mul_sum,sum_mul,mul_assoc]
  have ix := charge_mgf Prod.fst (fun i : G × D => L i.2) hw hp.1 hp.2 (fun i => hl i.2) hm hq he hg mom
  have id : ∑ i, q i*m i = avg y L := by
    simp only [m,avg,mul_sum,← mul_assoc]; rw [sum_comm]; simp only [← sum_mul,fit]
  rw [id,Fintype.sum_prod_type] at ix
  have b := live hy (t:=γ/3) ⟨by linarith [hg.1],by linarith [hg.2]⟩ L hl
  have prod := mul_le_mul ix b (sum_nonneg (fun a _ => mul_nonneg (hy.1 a) (exp_pos _).le)) (exp_pos _).le
  rw [← exp_add,show γ/3*((Fintype.card G:ℝ)*γ+η*√(Fintype.card G:ℝ))+(γ/3)^2 = γ/3*cost G η γ by unfold cost; ring] at prod
  refine le_trans (le_of_eq ?_) prod
  rw [sum_mul]; simp_rw [sum_mul,avg]; simp only [mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change p g*P g a*y b*exp (γ/3*(charge η γ p q g (L a) - L b)) = _
  rw [show γ/3*(charge η γ p q g (L a) - L b) = γ/3*(charge η γ p q g (L a) - avg y L) + γ/3*(avg y L-L b) by ring,exp_add]
  unfold w avg; ring

private theorem quiet_mgf (hm : 1 ≤ (M:ℝ)) (hq : q ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (hy : y ∈ stdSimplex ℝ D) (fit : ∀ a, ∑ g, q g*P g a = y a)
    (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1) (small : γ/3*cost G η γ ≤ 1)
    (e : Aux D n) (H : List (Visit G D)) :
    ∑ o, lazyWeight M P (learn η γ e) y H o * exp (γ/3*fee η γ e q H o) ≤ exp (γ/3*(2*cost G η γ/M)) := by
  let r := γ/3*cost G η γ
  have pos : 0 ≤ r := by have := hg.1; have := he.1; unfold r cost; positivity
  have er : exp r ≤ 1+2*r := by
    have b := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |r| ≤ 1 by rwa [abs_of_nonneg pos]))).2
    nlinarith only [b,mul_le_of_le_one_right pos (show r ≤ 1 from small)]
  have b := div_le_div_of_nonneg_right ((hit hq hP hy fit he hg e H).trans er) (show 0 ≤ (M:ℝ) by positivity)
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [lazyWeight,lazyLaw,weight,fee,mul_zero,exp_zero,mul_one,Fintype.sum_prod_type]
  have id (a b c d : ℝ) : a*b/(M:ℝ)*c*d = a*b*c*d/M := by ring
  simp only [id]
  simp only [fee,div_eq_mul_inv,← sum_mul] at b ⊢
  refine le_trans ?_ (add_one_le_exp _)
  unfold r at b; linarith only [b]

private theorem rate {k t r : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    let a := 1/t
    let b := r/(k*t)
    let c := k^2*b+a*k+b/3
    a ∈ Set.Ioc (0:ℝ) 1 ∧ b ∈ Set.Ioc (0:ℝ) 1 ∧ b/3*c ≤ 1 ∧
      b/3*(2*k/a+t^2*(2*c)-16*(k*t*r)) ≤ -(r^2) := by
  have kp : 0 < k := by linarith
  have tp : 0 < t := by linarith
  have rp : 0 < r := by linarith
  dsimp only
  have sx : r ≤ k*t := hrt.trans (le_mul_of_one_le_left tp.le hk)
  refine ⟨⟨by positivity,(div_le_one tp).mpr ht⟩,⟨by positivity,(div_le_one (by positivity)).mpr sx⟩,?_,?_⟩
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (show r^2 ≤ t^2 by nlinarith) (sq_nonneg k),
      mul_le_mul_of_nonneg_left (show r ≤ t^2 by nlinarith) (sq_nonneg k),show r^2 ≤ (k*t)^2 by nlinarith]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg k),
      mul_le_mul_of_nonneg_right (show 1 ≤ k^2 by nlinarith) rp.le, mul_nonneg (sq_nonneg k) rp.le]

def eta (T : ℕ) := 1/√(T:ℝ)
def gamma (G : Type) [Fintype G] (T : ℕ) (z : ℝ) := √z/(√(Fintype.card G:ℝ)*√(T:ℝ))

theorem fit_tail (hm : 1 ≤ (M:ℝ)) (hz : 1 ≤ z) (hT : z ≤ T) (hq : q ∈ stdSimplex ℝ G)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (fit : ∀ a, ∑ g, q g*P g a = y a)
    (e : Aux D n) (feed : (Fin (M*T) → D) → ℕ → D) (hfeed : ∀ u (i : Fin (M*T)), feed u i.val = u i) :
    avg (iid y (M*T)) (fun u => Clock.physical M P (learn (eta T) (gamma G T z) e)
      (fun h => if 32*√(Fintype.card G*T*z) ≤ total (gain {e with feedback := feed u}) h then 1 else 0) (M*T) []) ≤ exp (-z) := by
  let a := eta T
  let b := gamma G T z
  let X := √(Fintype.card G*T*z)
  have eq : X = √(Fintype.card G:ℝ)*√(T:ℝ)*√z := by unfold X; rw [sqrt_mul (by positivity),sqrt_mul (by positivity)]
  have k : 1 ≤ √(Fintype.card G:ℝ) := one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=G))
  have h := rate k (one_le_sqrt.mpr (hz.trans hT)) (one_le_sqrt.mpr hz) (sqrt_le_sqrt hT)
  dsimp only at h
  rw [sq_sqrt (Nat.cast_nonneg (Fintype.card G)),sq_sqrt (Nat.cast_nonneg T),sq_sqrt (by linarith : 0 ≤ z),← eq] at h
  obtain ⟨he,hg,small,bound⟩ := h
  let w := weight M P (learn a b e)
  let f : List (Visit G D) → ℝ := fun H => if 16*X ≤ total (realized e) H then 1 else 0
  have transform (u : Fin (M*T) → D) (h : Clock.History G D) :
      (if 32*X ≤ total (gain {e with feedback := feed u}) h then (1:ℝ) else 0) = f (record (feed u) h) := by
    rw [recorded]; unfold f; split_ifs <;> first | rfl | linarith
  change avg (iid y (M*T)) (fun u => Clock.physical M P (learn a b e)
    (fun h => if 32*X ≤ total (gain {e with feedback := feed u}) h then 1 else 0) (M*T) []) ≤ _
  simp_rw [compile (fun h => (learn_mem a b e h).1) hP,transform]
  rw [lazy_tree hy w f _ feed hfeed]
  have nn (H : List (Visit G D)) (o : Visit G D) : 0 ≤ lazyLaw w y H o := by
    cases o with
    | none => change 0 ≤ 1-1/(M:ℝ); exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hm)
    | some i => rcases i with ⟨g,d,j⟩; exact mul_nonneg (div_nonneg (mul_nonneg (learn_mem a b e (erase H) |>.1.1 g) ((hP g).1 d)) (Nat.cast_nonneg _)) (hy.1 j)
  have res := potential_tail (R:=16*X) (M*T) nn hg.1 (path hq he.1 hg.1 e)
    (quiet_mgf hm hq hP hy fit he hg small e)
  refine res.trans (exp_le_exp.mpr ?_)
  push_cast
  rw [show ∀ c : ℝ, (M:ℝ)*T*(2*c/M) = T*(2*c) by intro c; field_simp]
  exact bound

#print axioms learn_feedback
#print axioms fit_tail
end
end TransportGame.Pool.Physical
