import Pure.TransportLazy
import Pure.TransportFitRegret
import Pure.TransportCategoricalRealize
import Pure.TransportIdealReserve

/-! Compile an arbitrary adaptive lazy path into a capped categorical experiment.
The cap counts supplied/live pairs; quiet ticks use no query. -/
namespace TransportGame.Pool.Physical
open Finset Real Controlled Categorical
open scoped Classical
noncomputable section
variable {G D X : Type} [Fintype G] [Fintype D] {M : ℕ} {p : Clock.History G D → G → ℝ}
  {f : List (Visit G D) → ℝ}

theorem lazy_step (M : ℕ) (P : G → D → ℝ) (y : D → ℝ) (p : Clock.History G D → G → ℝ)
    (H : List (Visit G D)) (f : Visit G D → ℝ) :
    avg (lazyWeight M P p y H) f = 1/(M:ℝ)*avg (p (erase H)) (fun g => avg (P g) (fun a =>
      avg y (fun b => f (some (g,a,b)))))+(1-1/(M:ℝ))*f none := by
  unfold avg; rw [Fintype.sum_option,add_comm]; simp only [Fintype.sum_prod_type,lazyWeight,lazyLaw,weight,mul_sum]
  congr 1; exact sum_congr rfl fun g _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

private theorem unit_rate (hm : 1 ≤ (M:ℝ)) : 1/(M:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr hm⟩

theorem lazy_mem (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G) {P : G → D → ℝ} {y : D → ℝ}
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (H : List (Visit G D)) :
    lazyWeight M P p y H ∈ stdSimplex ℝ _ := by
  constructor
  · rintro (_|⟨g,a,b⟩)
    · exact sub_nonneg.mpr (unit_rate hm).2
    · exact mul_nonneg (div_nonneg (mul_nonneg ((hp _).1 g) ((hP g).1 a)) (Nat.cast_nonneg _)) (hy.1 b)
  · have e := lazy_step M P y p H (fun _ => 1)
    simp only [avg_const hy,avg_const (hP _),avg_const (hp _),mul_one,add_sub_cancel] at e
    simpa only [avg,mul_one,add_sub_cancel,add_sub_cancel_right,add_sub_cancel_left] using e

private theorem ceiling (hm : 1 ≤ (M:ℝ)) (n B : ℕ) {x y u v : ℝ}
    (hit : |x-y| ≤ exp (2*n/M-B)) (skip : |u-v| ≤ exp (2*n/M-(B+1))) :
    |1/(M:ℝ)*x+(1-1/(M:ℝ))*u-(1/(M:ℝ)*y+(1-1/(M:ℝ))*v)| ≤ exp (2*(n+1)/M-(B+1)) := by
  let a := 1/(M:ℝ)
  let t := 2*(n:ℝ)/M-(B+1)
  have ha := (unit_rate hm).1
  have hb := sub_nonneg.mpr (unit_rate hm).2
  have cost : |x-y| ≤ exp t * exp 1 := by rw [← exp_add,show t+1=2*n/(M:ℝ)-B by unfold t; ring]; exact hit
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left cost ha) (mul_le_mul_of_nonneg_left skip hb)).trans ?_
  rw [show 2*((n:ℝ)+1)/M-(B+1) = t+2*a by unfold t a; ring,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*a)) (exp_pos t).le)
  change a*(exp t*exp 1)+(1-a)*exp t ≤ _
  linarith only [mul_le_mul_of_nonneg_left exp_one_lt_three.le (mul_nonneg ha (exp_pos t).le)]

private theorem compile_at (x : X) (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G)
    (hf : Reserve.Test01 f) (n B : ℕ) (H : List (Visit G D)) :
    ∃ e : Experiment (X × Option G) D (2*B), ∀ w, (∀ a, w a ∈ stdSimplex ℝ D) →
      |report e w - tree (lazyWeight M (fun g => w (x,some g)) p (w (x,none))) f n H| ≤ exp (2*n/M-B) := by
  induction n generalizing B H with
  | zero =>
    refine ⟨draw (Crossing.valid (hf H)) (fun b => (Test.stop b).pure),fun w _ => ?_⟩
    simp [report,draw_avg,Test.pure,win,tree,Crossing.bit]; positivity
  | succ n ih =>
    cases B with
    | zero =>
      refine ⟨(Test.stop false).pure,fun w hw => ?_⟩
      have h (k : ℕ) (R : List (Visit G D)) : tree (lazyWeight M (fun g => w (x,some g)) p (w (x,none))) f k R ∈ Set.Icc (0:ℝ) 1 := by
        induction k generalizing R with
        | zero => exact hf R
        | succ k ih => exact Reserve.average_test (lazy_mem hm hp (fun g => hw (x,some g)) (hw (x,none)) R) (fun o => ih (o::R))
      simp only [report,Test.pure,LinearMap.proj_apply,win,Bool.false_eq_true,if_false,zero_sub,abs_neg,abs_of_nonneg (h _ _).1,Nat.cast_zero,sub_zero]
      exact (h _ _).2.trans (one_le_exp_iff.mpr (by positivity))
    | succ B =>
      have quietH := ih (B+1) (none::H)
      choose go hg using fun (g : G) (a b : D) => ih B (some (g,a,b)::H)
      choose live hl using fun g a => Categorical.observe (x,none) (go g a)
      choose hit hh using fun g => Categorical.observe (x,some g) (live g)
      rw [Nat.mul_succ,show 2*B+2 = 2*B+1+1 by omega] at quietH ⊢
      obtain ⟨quiet,hq⟩ := quietH
      refine ⟨draw (Crossing.valid (unit_rate hm)) (fun b => if b then draw (hp (erase H)) hit else quiet),fun w hw => ?_⟩
      let F := fun o => tree (lazyWeight M (fun g => w (x,some g)) p (w (x,none))) f n (o::H)
      have eh (g : G) : report (hit g) w = avg (w (x,some g)) (fun a => avg (w (x,none)) (fun b => report (go g a b) w)) := by
        rw [(hh g w).2]; simp only [fun a => (hl g a w).2,avg]
      have step : tree (lazyWeight M (fun g => w (x,some g)) p (w (x,none))) f (n+1) H = _ :=
        lazy_step M _ _ _ H F
      rw [step]; simp only [report,draw_avg,Fintype.sum_bool,Crossing.bit,if_true,Bool.false_eq_true,if_false]
      change |1/(M:ℝ)*avg (p (erase H)) (fun g => report (hit g) w)+(1-1/(M:ℝ))*report quiet w - _| ≤ _
      simp_rw [eh]; push_cast
      refine ceiling hm n B ?_ (by simpa only [Nat.cast_add,Nat.cast_one] using hq w hw)
      exact Reserve.avg_abs_error (hp _) fun g => Reserve.avg_abs_error (hw _) fun a => Reserve.avg_abs_error (hw _) fun b => hg g a b w hw

theorem compile_lazy (x : X) (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G)
    (hf : Reserve.Test01 f) (T : ℕ) :
    ∃ e : Experiment (X × Option G) D (8*T), ∀ w, (∀ a, w a ∈ stdSimplex ℝ D) →
      |report e w - tree (lazyWeight M (fun g => w (x,some g)) p (w (x,none))) f (M*T) []| ≤ exp (-(T:ℝ)) := by
  rw [show 8*T = 2*(4*T) by ring]
  obtain ⟨e,h⟩ := compile_at x hm hp hf (M*T) (4*T) []
  refine ⟨e,fun w hw => (h w hw).trans (exp_le_exp.mpr ?_)⟩
  push_cast; field_simp; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) T)]

variable {n T : ℕ} {e e' : Aux D n} {U : ℝ → ℝ}

omit [Fintype G] [Fintype D] in
theorem gain_congr (h : Clock.History G D) (o : Option (G × D))
    (href : ∀ a, Crossing.cnt (e.ref a) = Crossing.cnt (e'.ref a))
    (hr : e.reserve h.length = e'.reserve h.length) (hb : e.feedback h.length = e'.feedback h.length) :
    gain e h o = gain e' h o := by cases o <;> simp only [gain,values,gradAt,href,hr,hb]

omit [Fintype D] in
theorem learn_congr [Nonempty G] (η γ : ℝ) (h : Clock.History G D)
    (href : ∀ a, Crossing.cnt (e.ref a) = Crossing.cnt (e'.ref a))
    (hr : ∀ j, j < h.length → e.reserve j = e'.reserve j) :
    learn η γ e h = learn η γ e' h := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    rw [List.length_cons] at hr
    have prev := ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))
    cases o <;> simp only [learn,prev,loss,values,gradAt,href,hr _ (Nat.lt_succ_self _)]

theorem compile_gain (x : X) (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G)
    (hu : Reserve.Test01 U) (e : Aux D n) (feed : (Fin (M*T) → D) → ℕ → D)
    (hfeed : ∀ u (i : Fin (M*T)), feed u i.val = u i) :
    ∃ E : Experiment (X × Option G) D (8*T), ∀ w, (∀ a, w a ∈ stdSimplex ℝ D) →
      |report E w - avg (iid (w (x,none)) (M*T)) (fun u => Clock.physical M (fun g => w (x,some g)) p
        (fun h => U (total (gain {e with feedback := feed u}) h)) (M*T) [])| ≤ exp (-(T:ℝ)) := by
  let F := fun H : List (Visit G D) => U (2*total (realized e) H)
  obtain ⟨E,hE⟩ := compile_lazy x hm hp (f:=F) (fun _ => hu _) T
  refine ⟨E,fun w hw => ?_⟩
  have eq (u : Fin (M*T) → D) (h : Clock.History G D) : U (total (gain {e with feedback := feed u}) h) = F (record (feed u) h) := by
    rw [recorded]
  simp_rw [compile hp (fun g => hw (x,some g)),eq]
  rw [lazy_tree (hw (x,none)) _ F _ feed hfeed]
  exact hE w hw

#print axioms compile_lazy
#print axioms compile_gain
#print axioms learn_congr
end
end TransportGame.Pool.Physical
