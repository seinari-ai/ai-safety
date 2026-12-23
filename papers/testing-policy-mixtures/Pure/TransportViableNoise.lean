import Pure.TransportFinalNoise
import Pure.TransportTapeTail
import Pure.TransportViable

/-! Deterministic tape compensation on every viable path. Within a tick,
only the symbol that arrived can change its gradient. -/
namespace TransportGame.Pool.Physical
open Finset Real Crossing Compensated Clock
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {M H : ℕ} {p : History G D → G → ℝ} {P : G → D → ℝ}
  {x : Clock.Tape D M H} {h : History G D}

private theorem bin_bound {n k r : ℕ} (hm : 1 ≤ (M:ℝ)) (t : Word n) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1)
    (l : ℕ) (b : Bool) (v : ℝ) (v1 : v ≤ 1) (rate : |(r:ℝ)-M*v| ≤ 1)
    (a : prior t k = l) (e : prior t (k+r) = l+if b then 1 else 0) :
    noise (1/(M:ℝ)^2) g t k - noise (1/(M:ℝ)^2) g t (k+r) ≤
      (if b then 4/(M:ℝ)-g l else 0) + v*g l/M + 1/(M:ℝ)^2 := by
  have mp : 0 < (M:ℝ) := by linarith
  have er : ((r:ℝ)-M*v)*g l ≤ 1 := by
    refine (le_abs_self _).trans ?_; rw [abs_mul]; exact mul_le_one₀ rate (abs_nonneg _) (hg _)
  have q : (∑ j ∈ range r, g (prior t (k+j))) ≤ r*g l+(if b then 4*(M:ℝ) else 0) := by
    cases b with
    | false =>
      simp at e
      have u (j) (hj : j ∈ range r) : prior t (k+j) = l := by
        have c := Reserve.prior_mono t (show k ≤ k+j by omega)
        have d := Reserve.prior_mono t (show k+j ≤ k+r by have := mem_range.mp hj; omega)
        omega
      rw [sum_congr rfl (fun j hj => congrArg g (u j hj))]; simp
    | true =>
      have u := sum_le_sum (s:=range r) fun j _ => (abs_le.mp (hg (prior t (k+j)))).2
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at u
      simp only [if_true]; linarith only [u,hm,(abs_le.mp rate).2,mul_le_mul_of_nonneg_left v1 mp.le,
        mul_le_mul_of_nonneg_left (abs_le.mp (hg l)).1 (Nat.cast_nonneg r)]
  have d := telescoping k r (fun j => g (prior t j))
  unfold noise primitive; rw [a,e]; cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero,sum_range_succ] at q ⊢ <;>
    field_simp <;> linarith only [d,q,er]

def balance (M : ℕ) (P : G → D → ℝ) (p : History G D → G → ℝ) (g : D → ℕ → ℝ) (x : Clock.Tape D M H) (h : History G D) :=
  ∑ a, noise (1/(M:ℝ)^2) (g a) (fun j => x (a,j)) (cursor M P p h a)

variable (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
  (g : D → ℕ → ℝ) (hg : ∀ a i, |g a i| ≤ 1)
include hm hp hP hg

private theorem balance_step (o : Option (G × D)) (u : Viable M P p H x h)
    (v : Viable M P p H x (o::h)) (hl : (o::h).length ≤ H) :
    balance M P p g x h - balance M P p g x (o::h) ≤ surprise M P p g h o + (Fintype.card D+4:ℝ)/(M:ℝ)^2 := by
  have w := mix_mem hp hP h
  let b := fun a => match o with | none => false | some (_,i) => decide (a=i)
  have l (a : D) := u.seen_eq hp hP (by simp at hl; omega) a
  have r (a : D) : prior (fun j => x (a,j)) (cursor M P p (o::h) a) = seen h a + if b a then 1 else 0 := by
    rw [← v.seen_eq hp hP hl]; cases o <;> simp [seen,b]
  have step (a : D) := bin_bound hm (fun j => x (a,j)) (g a) (hg a) (seen h a) (b a) (mix P p h a)
    ((single_le_sum (s:=univ) (fun i _ => w.1 i) (mem_univ a)).trans_eq w.2) (tick_spec M hp hP h o a).2
    (l a).symm (by rw [← (tick_spec M hp hP h o a).1]; exact r a)
  have k := sum_le_sum (s:=univ) fun a _ => step a
  simp_rw [fun a => (tick_spec M hp hP h o a).1.symm] at k
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div] at k
  have J : (∑ a, if b a then 4/(M:ℝ)-g a (seen h a) else 0) = (match o with | none => (0:ℝ) | some (_,a) => adjust M g h a) := by
    cases o <;> simp [b,adjust]
  rw [J] at k; refine k.trans ?_
  unfold surprise avg adjust; simp only [mul_sub,sum_sub_distrib,← sum_mul,w.2,one_mul]; cases o <;> simp only <;> field_simp <;> linarith

theorem viable_noise (v : Viable M P p H x h) (hl : h.length ≤ H) :
    -balance M P p g x h ≤ total (surprise M P p g) h + h.length*((Fintype.card D+4:ℝ)/(M:ℝ)^2) := by
  induction v with
  | nil =>
    have a {n : ℕ} (u : Word n) : prior u 0 = 0 := by cases n <;> simp [prior]
    simp [balance,cursor,level,exposure,noise,primitive,a,total]
  | quiet u z ih =>
    have k := balance_step hm hp hP g hg none u (u.quiet z) hl
    rw [total,List.length_cons,Nat.cast_succ]; linarith only [k,ih (by simp at hl; omega)]
  | hit u i m q a ih =>
    have k := balance_step hm hp hP g hg _ u (u.hit i m q a) hl
    rw [total,List.length_cons,Nat.cast_succ]; linarith only [k,ih (by simp at hl; omega)]

#print axioms viable_noise
end
end TransportGame.Pool.Physical
