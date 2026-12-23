module

public import BSG.Response
public import BSG.LearnSpec
public import Mathlib.Data.Rat.Floor

/-! The exponentially fine grid is used as a reference in the proof. The
algorithm posts a polynomial list of prices, shared across sites. At a failed
trial, for some site the open gap just above its price contains a witness:
the reference price shifted up by one of `m+1` predetermined scales. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796»

def idx (N : ℕ) (x : ℚ) : ℕ := ⌊x * N⌋₊

def levels (N : ℕ) (M : Menu) : List ℚ := 2 :: M.map (fun y : ℕ => (y : ℚ)/N)

def probes (g : GameInput) (A t : ℚ) (N : ℕ) (q : MatrixQ) : List ℕ :=
  List.ofFn (fun j => idx N (quote g A t q j))

def witnessCount (g : GameInput) := (g.numTargets+1)*g.numTargets

def witnesses (g : GameInput) (A t : ℚ) (N : ℕ) (r : MatrixQ) : List ℕ :=
  (List.range (g.numTargets+1)).flatMap fun h =>
    List.ofFn fun j => idx N (quote g A t r j + scale A (1/N) h) + 1

variable {g : GameInput} {A t η : ℚ} {q r : MatrixQ} {N : ℕ}

private theorem idx_lt {x : ℚ} {y : ℕ} (hN : 0 < (N : ℚ)) (hx : 0 ≤ x) :
    idx N x < y ↔ x < (y : ℚ) / N := by
  rw [idx, Nat.floor_lt (mul_nonneg hx hN.le), lt_div_iff₀ hN]

private theorem idx_le {x : ℚ} {y : ℕ} (hN : 0 < (N : ℚ)) (hx : 0 ≤ x)
    (hy : y ≤ idx N x + 1) : (y : ℚ) / N ≤ x + 1/(N : ℚ) := by
  rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
  exact (Nat.cast_le.mpr hy).trans (by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hx hN.le)) 1)

private theorem idx_bound {x : ℚ} (hN : 0 < (N : ℚ)) (hx : 0 ≤ x) (hl : x < 3) :
    idx N x + 1 ≤ 3*N := by
  apply Nat.succ_le_of_lt
  rw [idx_lt hN hx, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hN.ne']
  exact hl

/-- Bids at the next grid level give the response bound at the reference. -/
theorem Posted.full (hr : Posted g A t r (levels N (List.range (3*N+1))))
    (b : Assignment g r) (H : Tame g A) (hN : 0 < (N : ℚ)) :
    Responds g A t r (A*(1/N)) := by
  intro i j k hp
  let w := idx N (quote g A t r k) + 1
  have hk := H.quote_nonneg b t k
  have hw : w ≤ 3*N := idx_bound hN hk (by linarith only [H.quote_upper b t k, H.inv_lt])
  have hw' : (w : ℚ)/N ∈ levels N (List.range (3*N+1)) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun y : ℕ => (y : ℚ) / N)
      (show w ∈ List.range (3*N+1) from List.mem_range.mpr (by omega)))
  have hx := (idx_lt (y := w) hN hk).mp (Nat.lt_succ_self _)
  exact (hr i j k hp _ hw' hx).trans (H.ask_upper i k (by positivity) (idx_le hN hk le_rfl))

/-- If the shifted reference levels are not missed, posted prices give
precisely the one-sided comparisons needed by the cut argument. -/
theorem Posted.shift {M : Menu} (hq : Posted g A t q (levels N M))
    (a : Assignment g q) (b : Assignment g r) (H : Tame g A)
    (hN : 0 < (N : ℚ)) (hsmall : scale A (1/N) g.numTargets ≤ 1)
    (miss : ¬ ∃ w ∈ witnesses g A t N r, w ≤ 3*N ∧ ∃ z ∈ probes g A t N q, Gap M z w)
    (h : ℕ) (hh : h ≤ g.numTargets) : Shift g A t t q r (scale A (1/N) h) := by
  intro i j k hp hqk
  let d := scale A (1/(N : ℚ)) h
  let z := idx N (quote g A t q k)
  let w := idx N (quote g A t r k + d) + 1
  have hz : z ∈ probes g A t N q := List.mem_ofFn.mpr ⟨k, rfl⟩
  have hw : w ∈ witnesses g A t N r :=
    List.mem_flatMap.mpr ⟨h, List.mem_range.mpr (by omega), List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  have hn : 0 ≤ 1/(N : ℚ) := by positivity
  have hd : 1/(N : ℚ) ≤ d := scale_ge H.one hn h
  have hdn := hn.trans hd
  have hdu : d ≤ 1 := (scale_mono H.one hn hh).trans hsmall
  have hkr := add_nonneg (H.quote_nonneg b t k) hdn
  have hwle : w ≤ 3*N := idx_bound hN hkr (by linarith only [H.quote_upper b t k, H.inv_lt,hdu])
  have hzw : z < w := Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right hqk hN.le))
  have ex : ∃ y ∈ M, z < y ∧ y ≤ w := by
    by_contra nh
    exact miss ⟨w,hw,hwle,z,hz,hzw,fun y hy hyz => lt_of_not_ge fun hwy => nh ⟨y,hy,hyz,hwy⟩⟩
  obtain ⟨y,hym,hzy,hyw⟩ := ex
  have hyl : (y : ℚ)/N ∈ levels N M := List.mem_cons_of_mem _
    (List.mem_map_of_mem (f := fun y : ℕ => (y : ℚ)/N) hym)
  have hym' := (idx_lt hN (H.quote_nonneg a t k)).mp hzy
  have hu : (y : ℚ)/N ≤ quote g A t r k + (2*d) := by
    linarith only [idx_le hN hkr hyw, hd]
  apply (hq i j k hp _ hyl hym').trans
  convert H.ask_upper i k (by positivity) hu using 1
  dsimp [d]; ring

/-- The reference profile is needed for this existence proof, never as an
input to `trial` or to the menu learner. -/
theorem grid_learnable (H : Tame g A) (hN : 0 < (N : ℚ))
    (hsmall : scale A (1/N) g.numTargets ≤ 1)
    (hη : 4*A^5*scale A (1/N) g.numTargets ≤ η)
    (trial : Menu → MatrixQ) (pass : Menu → Bool)
    (htrial : ∀ M, Assignment g (trial M) ∧ Posted g A t (trial M) (levels N M))
    (hpass : ∀ M, Responds g A t (trial M) η → pass M = true) :
    Learnable (3*N) (witnessCount g) (fun M => (pass M, probes g A t N (trial M))) := by
  let full := List.range (3*N+1)
  obtain ⟨b, hb⟩ := htrial full
  refine ⟨witnesses g A t N (trial full), ?_, ?_⟩
  · simp [witnesses, witnessCount, List.length_flatMap, List.map_const']
  intro M _ hfail
  constructor
  · simp only [probes, List.length_ofFn, witnessCount, Nat.succ_mul]; omega
  by_contra miss
  obtain ⟨a, ha⟩ := htrial M
  have hp := a.responds b H (by positivity) (hb.full b H hN) (ha.shift a b H hN hsmall miss)
  exact Bool.noConfusion ((hpass M (hp.mono hη)).symm.trans hfail)

end BSG
