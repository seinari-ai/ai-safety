module

public import BSG.ProfileExact
public import BSG.RecoverPoly

/-! Polynomial-time construction of the linear correction instance and
of the final strategies. Filtering avoids explicit tests of implications:
every candidate inequality which holds within the requested tolerance is used. -/

@[expose] public section
namespace BSG.Profile
open Arxiv.«2610.08796» Groundwork

def bits (k : ℕ) (g : GameInput) := (len (rows g) + 2) ^ k

def tolerance (k : ℕ) (g : GameInput) : ℚ := 1 / 2 ^ bits k g

def selected (k : ℕ) (g : GameInput) (e : EquilibriumOutput) :=
  (rows g).filter fun r => decide (rowEval r (encode g e) ≤ r.2 + tolerance k g)

def fixProfile (k : ℕ) (recover : List Row × List ℚ → List ℚ)
    (g : GameInput) (e : EquilibriumOutput) :=
  decode g (recover (selected k g e, encode g e))

def correct (k : ℕ) (recover : List Row × List ℚ → List ℚ)
    (p : GameInput × EquilibriumOutput) := normalize p.1 (fixProfile k recover p.1 p.2)

variable {α : Type} [Enc α] {g : α → GameInput} {e : α → EquilibriumOutput}
  {i j t s : α → ℕ} {c d : α → ℚ}

@[fun_prop] theorem poly_targets (hg : PolyT g) : PolyT fun p => targets (g p) :=
  PolyT.range (Unary.of_length hg.snd.fst)

@[fun_prop] theorem poly_types (hg : PolyT g) : PolyT fun p => types (g p) :=
  PolyT.range (Unary.of_length hg.snd.snd)

@[fun_prop] theorem poly_x (he : PolyT e) (ht : PolyT t) : PolyT fun p => x (e p) (t p) := by
  unfold x; fun_prop

@[fun_prop] theorem poly_entry {q : α → MatrixQ} (hq : PolyT q) (hi : PolyT i) (ht : PolyT t) :
    PolyT fun p => entry (q p) (i p) (t p) := by unfold entry; fun_prop

@[fun_prop] theorem poly_pack {a : α → ℕ → ℚ} {q : α → ℕ → ℕ → ℚ}
    (hg : PolyT g) (ha : PolyT fun p : α × ℕ => a p.1 p.2)
    (hq : PolyT fun p : (α × ℕ) × ℕ => q p.1.1 p.1.2 p.2) :
    PolyT fun p => pack (g p) (a p) (q p) := by
  have htr : PolyT (fun p : α × ℕ => targets (g p.1)) := (poly_targets hg).comp PolyT.id'.fst
  have line := PolyT.map (f := fun p : α × ℕ => q p.1 p.2) hq htr
  have hq' := PolyT.flatMap (f := fun p k => (targets (g p)).map (q p k)) line (poly_types hg)
  exact PolyT.append (PolyT.map (f := a) ha (poly_targets hg)) hq'

@[fun_prop] theorem poly_encode (hg : PolyT g) (he : PolyT e) :
    PolyT fun p => encode (g p) (e p) := by unfold encode; fun_prop

@[fun_prop] theorem poly_decode {l : α → List ℚ} (hg : PolyT g) (hl : PolyT l) :
    PolyT fun p => decode (g p) (l p) := by unfold decode GameInput.numTargets; fun_prop

@[fun_prop] theorem poly_priorAt (hg : PolyT g) (hi : PolyT i) :
    PolyT fun p => priorAt (g p) (i p) := by unfold priorAt; fun_prop

@[fun_prop] theorem poly_pay (hg : PolyT g) (hi : PolyT i) (ht : PolyT t) :
    PolyT fun p => pay (g p) (i p) (t p) := by unfold pay; fun_prop

@[fun_prop] theorem poly_spike (ht : PolyT t) (hc : PolyT c) (hj : PolyT j) :
    PolyT fun p => spike (t p) (c p) (j p) := by unfold spike; fun_prop

@[fun_prop] theorem poly_total (hg : PolyT g) (hc : PolyT c) :
    PolyT fun p => total (g p) (c p) := by unfold total; fun_prop

@[fun_prop] theorem poly_bound (hg : PolyT g) (ht : PolyT t) (hc : PolyT c) (hd : PolyT d) :
    PolyT fun p => bound (g p) (t p) (c p) (d p) := by unfold bound; fun_prop

@[fun_prop] theorem poly_mass (hg : PolyT g) (hi : PolyT i) (hc : PolyT c) :
    PolyT fun p => mass (g p) (i p) (c p) := by unfold mass; fun_prop

@[fun_prop] theorem poly_support (hg : PolyT g) (hi : PolyT i) (ht : PolyT t) (hc : PolyT c) :
    PolyT fun p => support (g p) (i p) (t p) (c p) := by unfold support; fun_prop

@[fun_prop] theorem poly_compareCost (hg : PolyT g) (hi : PolyT i) (ht : PolyT t) (hs : PolyT s) :
    PolyT fun p => compareCost (g p) (i p) (t p) (s p) := by unfold compareCost slope; fun_prop

@[fun_prop] theorem poly_compareGain (hg : PolyT g) (ht : PolyT t) (hs : PolyT s) :
    PolyT fun p => compareGain (g p) (t p) (s p) := by unfold compareGain benefit; fun_prop

@[fun_prop] theorem poly_rows (hg : PolyT g) : PolyT fun p => rows (g p) := by
  unfold rows; fun_prop

theorem unary_bits (k : ℕ) : Unary (bits k) :=
  ((poly_rows PolyT.id').unary_len.add (Unary.const 2)).powConst k

@[fun_prop] theorem poly_tolerance (k : ℕ) (hg : PolyT g) : PolyT fun p => tolerance k (g p) := by
  refine PolyT.divQ (PolyT.const 1) ?_
  exact (PolyT.two_pow ((unary_bits k).comp hg)).natCastQ.congr fun p => by
    rw [Nat.cast_pow, Nat.cast_ofNat]

@[fun_prop] theorem poly_selected (k : ℕ) (hg : PolyT g) (he : PolyT e) :
    PolyT fun p => selected k (g p) (e p) := by unfold selected; fun_prop

@[fun_prop] theorem poly_price (hg : PolyT g) (he : PolyT e) (hi : PolyT i) (ht : PolyT t) :
    PolyT fun p => price (g p) (e p) (i p) (t p) := by unfold price slope; fun_prop

@[fun_prop] theorem poly_best (hg : PolyT g) (he : PolyT e) (hi : PolyT i) :
    PolyT fun p => best (g p) (e p) (i p) := by unfold best cheapest; fun_prop

@[fun_prop] theorem poly_prob (hg : PolyT g) (he : PolyT e) (hi : PolyT i) (ht : PolyT t) :
    PolyT fun p => prob (g p) (e p) (i p) (t p) := by unfold prob; fun_prop

@[fun_prop] theorem poly_normalize (hg : PolyT g) (he : PolyT e) :
    PolyT fun p => normalize (g p) (e p) := by unfold normalize; fun_prop

theorem poly_correct (k : ℕ) {recover : List Row × List ℚ → List ℚ} (hr : PolyT recover) :
    PolyT (correct k recover) := by
  unfold correct fixProfile
  exact poly_normalize PolyT.id'.fst (poly_decode PolyT.id'.fst (hr.comp (by fun_prop)))

end BSG.Profile
