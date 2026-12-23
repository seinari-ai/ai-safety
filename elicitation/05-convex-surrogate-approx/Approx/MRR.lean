import Approx.Filter

/-!
# Reciprocal rank: two compression scales

The first scheme discards late prefixes. The second one keeps every prefix
and discards high-order interactions instead. Bounds hold for arbitrary
joint relevance laws, with ties and the empty outcome allowed.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Rewards Chain

variable {X : Type*} [DecidableEq X] [Fintype X] {r k : ℕ} {ε : ℝ}

abbrev MRR (X : Type*) [DecidableEq X] [Fintype X] := gain (no_hit (X := X) reciprocal)

instance ordersNonempty : Nonempty (Order X) := ⟨ref X⟩

/-- The decision loss agrees in *differences* on every signed measure, so
its scale, and hence every ε, is preserved. -/
theorem gap_run {d : ℕ → ℝ} {V : Finset X → Finset X → ℝ}
    {R : Order X → Vector (Finset X) →ₗ[ℝ] ℝ} {G : Finset X → Finset X → X → ℝ}
    (hR : ∀ (a : Order X) (y : Finset X), R a (Pi.single y 1) =
      walk (fun s => drop d #s * V y s) ∅ a.val)
    (hG : ∀ y s i, i ∉ s → G y s i = d (#s+1) * (V y (insert i s) - V y s))
    (a b : Order X) (p : Vector (Finset X)) : R a p - R b p =
    ∑ y, p y * (run (G y) ∅ a.val - run (G y) ∅ b.val) := by
  let C (y : Finset X) := d (Fintype.card X + 1) * V y univ - d 1 * V y ∅
  have he (a : Order X) (y : Finset X) : run (G y) ∅ a.val = R a (Pi.single y 1) + C y := by
    have ha := valid.mp a.property
    have hs : a.val.toFinset = univ := by ext i; simp [ha.mem_iff]
    rw [by_parts (ha.nodup_iff.mpr (nodup_toList _)) (by simp) d (V y) _ (hG y),hR]
    simp only [hs,empty_union,card_univ,card_empty,C,zero_add,add_sub_assoc]
  simp only [he,add_sub_add_right_eq_sub,mul_sub,sum_sub_distrib,sum_basis]

theorem mrr_gap (a b : Order X) (p : Vector (Finset X)) : MRR X a p - MRR X b p =
    ∑ y, p y * (run (first reciprocal y) ∅ a.val - run (first reciprocal y) ∅ b.val) :=
  gap_run no_hit_atom (fun y s i _ => hit_increment y s i) a b p

theorem drop_pos (i : ℕ) : 0 < drop reciprocal i := sub_pos.mpr (reciprocal_dec i)

theorem pos (i : ℕ) : 0 < reciprocal i := by
  cases i with
  | zero => norm_num [reciprocal]
  | succ i => simp [reciprocal]; positivity

omit [Fintype X] in
/-- Charge each prefix to the fall in a potential, in either direction. -/
theorem telescopes (f g : Finset X → ℝ) (B : ℕ → ℝ) (hb : ∀ i, 0 ≤ B i)
    (h : ∀ s, f s - g s ≤ B #s - B (#s+1)) {l : List X} {s : Finset X}
    (hl : l.Nodup) (hs : ∀ i ∈ l, i ∉ s) : walk f s l - walk g s l ≤ B (#s+1) := by
  induction l generalizing s with
  | nil => simpa [walk] using hb (#s+1)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hx := hs i (by simp)
    have hz := ih (s := insert i s) hl (fun j hj hh => (mem_insert.mp hh).elim
      (fun he => hi (he ▸ hj)) (hs j (List.mem_cons_of_mem _ hj)))
    have hy := h (insert i s)
    rw [card_insert_of_notMem hx] at hz hy
    rw [walk,walk]; linarith

theorem walk_low (f : Finset X → Finset X → ℝ) (h : ∀ s, low k (f s))
    (s : Finset X) (l : List X) :
    low k (fun y => walk (fun t => drop reciprocal #t * f t y) s l) := by
  induction l generalizing s with
  | nil => exact low.const 0
  | cons i l ih => exact ((h (insert i s)).scale _).add (ih _)

/-- Positive and negative errors have distinct telescoping budgets. -/
theorem estimate (hε : 0 ≤ ε) (f : Finset X → Finset X → ℝ) (h : ∀ s, low k (f s))
    (B C : ℕ → ℝ) (hb : ∀ i, 0 ≤ B i) (hc : ∀ i, 0 ≤ C i) (ht : B 1 + C 1 ≤ ε)
    (he : ∀ s y, drop reciprocal #s * (missed y s - f s y) ≤ B #s - B (#s+1) ∧
      drop reciprocal #s * (f s y - missed y s) ≤ C #s - C (#s+1)) :
    dim (MRR X) hε ≤ orders (Fintype.card X) k := by
  let W (a : Order X) := test (fun y => walk (fun t => drop reciprocal #t * f t y) ∅ a.val)
  have hw (a : Order X) (y : Finset X) : W a (Pi.single y 1) =
      walk (fun t => drop reciprocal #t * f t y) ∅ a.val := test_atom _ _
  refine le_trans (b := rank W (ref X)) (minimal hε (proxy _ (fun _ => -C 1) ?_))
    (rank_le _ fun a => by simp_rw [hw]; exact walk_low _ h ∅ _)
  intro a y
  unfold MRR; rw [hw,no_hit_atom]
  have hl := (valid.mp a.property).nodup_iff.mpr (nodup_toList _)
  have hp := telescopes (fun t => drop reciprocal #t * missed y t)
    (fun t => drop reciprocal #t * f t y) B hb
    (fun s => by simpa only [mul_sub] using (he s y).1) hl (s := ∅) (by simp)
  have hm := telescopes (fun t => drop reciprocal #t * f t y)
    (fun t => drop reciprocal #t * missed y t) C hc
    (fun s => by simpa only [mul_sub] using (he s y).2) hl (s := ∅) (by simp)
  rw [card_empty,zero_add] at hp hm
  constructor <;> linarith

theorem truncated (hε : 0 ≤ ε) (h : reciprocal (k+1) ≤ ε) :
    dim (MRR X) hε ≤ orders (Fintype.card X) k := by
  let f (s y : Finset X) := if #s ≤ k then missed y s else 0
  let C (i : ℕ) := reciprocal (max i (k+1))
  refine estimate hε f (fun s => ?_) (fun _ => 0) C (fun _ => le_rfl)
    (fun i => (pos _).le) (by simpa [C] using h) (fun s y => ?_)
  · by_cases hs : #s ≤ k
    · simp only [f,if_pos hs]; exact (low.miss s).lift hs
    · simp only [f,if_neg hs]; exact low.const 0
  by_cases hs : #s ≤ k
  · simp [f,hs,C,max_eq_right (show #s ≤ k+1 by omega)]
  have h₁ : k+1 ≤ #s := by omega
  have hd := drop_pos #s
  simp only [f,if_neg hs,C,max_eq_left h₁,max_eq_left (show k+1 ≤ #s+1 by omega),missed]
  unfold drop at hd ⊢
  split <;> constructor <;> linarith

theorem filtered [Nonempty X] (hε : 0 ≤ ε) {b : ℝ} (hb : 0 ≤ b)
    (h : b ≤ wave r (edge (Fintype.card X))) (he : 2/(1+b) ≤ ε) :
    dim (MRR X) hε ≤ orders (Fintype.card X) (2^r) := by
  refine estimate hε (mask r) (mask_degree r) (fun i => reciprocal i * ε) (fun _ => 0)
    (fun i => mul_nonneg (pos _).le hε) (fun _ => le_rfl) (by simp [reciprocal]) (fun s y => ?_)
  obtain ⟨hl,hu⟩ := mask_error hb h s y
  constructor
  · rw [← sub_mul]; exact mul_le_mul_of_nonneg_left (hu.trans he) (drop_pos _).le
  · rw [sub_self]; exact mul_nonpos_of_nonneg_of_nonpos (drop_pos _).le
      (sub_nonpos.mpr (sub_nonneg.mp hl))

/-- Simultaneously for all ambient sizes, exponents and budgets. -/
theorem compressed [Nonempty X] (hε : 0 ≤ ε) (l : ℕ) (hr : Fintype.card X ≤ 4^r)
    (he : 2 / (1 + 3^(2^l)) ≤ ε) :
    dim (MRR X) hε ≤ (Fintype.card X + 1) ^ (2^(r+l)) :=
  (filtered hε (by positivity) (boost l Fintype.card_pos hr) he).trans (orders_le _ _)

end ConvexReports.Approx
