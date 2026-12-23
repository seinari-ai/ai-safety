import Pure.UniversalPrior.RawDefs

/-! The early cylinder is always open. Race a high capital certificate
there against a payment at the chosen bit. A payment buys a diversion to
the other bit. The integer counter prices the diversions still available. -/
namespace UniversalPrior.Atomless
open Primrec Finset Relation
open scoped Classical
noncomputable section

def stake (μ : Word → ℝ) (v : Node) := val v.2.1 * μ v.1
def cap (i n : ℕ) := 2 * e (2*i) * n
def rootNode (i : ℕ) : Node := ([],(1,0),2^(2*i+5))

theorem prim_root : Primrec rootNode := (const []).pair ((const (1,0)).pair
  (prim_pow2.comp (nat_add.comp (nat_mul.comp (const 2) .id) (const 5))))

def high (μ M : Word → ℝ) (z : ℕ × Node × Plan) :=
  cap z.1 z.2.1.2.2 * (val z.2.1.2.1 * μ z.2.2.2.2.1) < M z.2.2.2.2.1

def paid (μ M : Word → ℝ) (z : ℕ × Node × Plan) :=
  16 * e (2*z.1) * val z.2.1.2.1 * μ z.2.2.1 < M (z.2.2.1 ++ [z.2.2.2.1])

variable {μ M : Word → ℝ} {P : Pick} {D : Rate} {L R : Race}

theorem contests (hμ : Source μ) (hm : Lower M) : REPred (high μ M) ∧ REPred (paid μ M) := by
  let X := ℕ × Node × Plan
  have hi : Primrec (fun z : X => 2^(2*z.1+5)) := prim_pow2.comp
    (nat_add.comp (nat_mul.comp (const 2) fst) (const 5))
  have hs : Primrec (fun z : X => z.2.1.2.1) := fst.comp (snd.comp (fst.comp snd))
  have hn : Primrec (fun z : X => z.2.1.2.2) := snd.comp (snd.comp (fst.comp snd))
  have hy : Primrec (fun z : X => z.2.2.1) := fst.comp (snd.comp snd)
  have hw : Primrec (fun z : X => z.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have hz := list_concat.comp hy (fst.comp (snd.comp (snd.comp snd)))
  have den := nat_mul.comp hi (succ.comp (snd.comp hs))
  constructor
  · refine (hμ.re_compare hm hw hw (nat_mul.comp (nat_mul.comp (const 2) hn) (fst.comp hs)) den).of_eq ?_
    intro z
    simp only [high,cap,e,val,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ]
    field_simp
  · refine (hμ.re_compare hm hy hz (nat_mul.comp (const 16) (fst.comp hs)) den).of_eq ?_
    intro z
    simp only [paid,e,val,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ]
    field_simp

structure Rules (μ M : Word → ℝ) (P : Pick) (D : Rate) (L R : Race) : Prop where
  src : Source μ
  uni : Universal M
  pick : ∀ j x, 0 < μ x → ∃! p, P j x p
  good : ∀ j x p, P j x p → Good μ j x p
  rate : ∀ j x u s, 0 < μ x → 0 < μ u → 0 < val s → ∃! q, D j x u s q
  fits : ∀ j x u s q, D j x u s q → (1-2*e j)*(val s*μ x) < val q * μ u ∧
        val q * μ u < (1-e j)*(val s*μ x) ∧ 0 < val q
  race : ∀ z, (L z → high μ M z) ∧ (R z → paid μ M z) ∧
        (high μ M z ∨ paid μ M z → L z ∨ R z) ∧ ¬ (L z ∧ R z)

variable (h : Rules μ M P D L R)

theorem semi_below {Q : Word → ℝ} (hq : Semimeasure Q) {x y : Word} (h : x <+: y) : Q y ≤ Q x := by
  have hs : IsAntichain List.IsPrefix (({y} : Finset Word) : Set Word) := by simp
  simpa only [sum_singleton,if_pos h] using antichain_below hq.nonneg hq.step hs x

def Live (μ M : Word → ℝ) (P : Pick) (D : Rate) (L R : Race) (i : ℕ) (v : Node) :=
  ReflTransGen (Edge P D L R i) (rootNode i) v ∧
  cap i v.2.2 ≤ 2 ∧ M v.1 ≤ cap i v.2.2 * stake μ v

include h in
theorem live_root (i : ℕ) : Live μ M P D L R i (rootNode i) := by
  have hc : cap i (rootNode i).2.2 = 2 := by simp [cap,e,rootNode]
  refine ⟨.refl,hc.le,?_⟩
  rw [hc]
  simp only [stake,rootNode,h.src.root]
  norm_num [val]; linarith [h.uni.1.root]

include h in
theorem live_pos {i v} (hv : Live μ M P D L R i v) :
    0 < val v.2.1 ∧ 0 < μ v.1 ∧ 0 < v.2.2 := by
  have hp := (h.uni.pos _).trans_le hv.2.2
  have hc : 0 ≤ cap i v.2.2 := mul_nonneg (mul_nonneg (by norm_num) (e_pos _).le) (by positivity)
  have hs := pos_of_mul_pos_right hp hc
  exact ⟨pos_of_mul_pos_left hs (h.src.nonneg _),pos_of_mul_pos_right hs (val_nonneg _),
    Nat.pos_of_ne_zero fun hz => by simp [cap,hz] at hp⟩

end
end UniversalPrior.Atomless
