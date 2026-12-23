import Pure.UniversalPrior.MaskedGuard
import Pure.UniversalPrior.SchnorrPermanent
import Pure.UniversalPrior.SchnorrTrial

namespace UniversalPrior.Masked
open Weak
open scoped Classical

/-- Keep the complete transcript index as the tick. Only the position on
    the source path is rescaled, so every installation lies in phase zero. -/
def stampAt (w : System) (i t : ℕ) := w.period * stamp i t

theorem stamp_dvd (w : System) (i t : ℕ) : w.period ∣ stampAt w i t := dvd_mul_right _ _

theorem stamp_ge (w : System) (i t : ℕ) : t ≤ stampAt w i t :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos (span i))).trans (Nat.le_mul_of_pos_left _ w.period_pos)

theorem stamp_gap (w : System) (i : ℕ) {s t : ℕ} (hst : s < t) :
    stampAt w i s + span i < stampAt w i t := by
  have h : stampAt w i (s+1) = stampAt w i s + w.period * (span i+1) := by
    rw [stampAt,stampAt,stamp,stamp,Nat.mul_succ,Nat.mul_add]
  have h₁ : stampAt w i (s+1) ≤ stampAt w i t := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hst)
  have h₂ := Nat.le_mul_of_pos_left (span i+1) w.period_pos
  omega

theorem stamp_mono (w : System) (i : ℕ) : StrictMono (stampAt w i) :=
  fun _ _ h => (Nat.le_add_right _ _).trans_lt (stamp_gap w i h)

noncomputable section
def seligible (W : System) (i : ℕ) (v : Round) (c : List Word) (l : List Mask) (h : Mask) (y : Word) : Prop :=
  y.length = h.2.1 ∧ h.1 <+: y ∧ v.1 <+: y ∧ (∀ a ∈ c, ¬ a <+: y) ∧
    (∀ x ∈ h.2.2, ¬ x <+: y) ∧ live W y ∧ (∀ g ∈ l, g.2.1 < h.2.1 → g.1 <+: y →
      (∀ x ∈ g.2.2, ¬ x <+: y) → W.cell i (y.take g.2.1) <+: y)

def spayList (W : System) (b : PayCheck) (i : ℕ) (v : Round) (c : List Word) (l : List Mask)
    (h : Mask) (k : ℕ) : List Word :=
  (layerWords h.2.1).filter fun y =>
    decide (seligible W i v c l h y ∧ ∃ n ≤ k, b ((i,v,y),n) = true)

def smenu (W : System) (G : Check) (i : ℕ) (v : Round) (j : ℕ) (q c : List Word) (l : List Mask) : List Word :=
  ((layerWords (depth W i v j)).filter fun x => G (true,i,v,q,c,l,x)).take 1

def response (W : System) (a : Program) (i : ℕ) (v : Round) (t j : ℕ) := a ((j,prec W i v j),epoch t)
def purge (W : System) (a : Program) (i : ℕ) (v : Round) (t : ℕ) (s : SAgenda) :=
  s.filter (fun r => (response W a i v t r.1).isSome)

def install (W : System) (G : Check) (i : ℕ) (v : Round) (s : SLedger) (j t : ℕ) (q : List Word) : SAgenda :=
  if depth W i v j + W.gap ≤ stampAt W i t then
    (smenu W G i v j q s.1 (higher s.2 j)).map (fun x => (j,x,stampAt W i t,lowerChunks s.2 j))
  else []

def renew (W : System) (G : Check) (i : ℕ) (v : Round) (s : SLedger) (j t : ℕ) (q : List Word) : SAgenda :=
  if sslots s.2 j = [] then install W G i v s j t q ++ s.2
  else s.2.filter (fun r => decide (r.1 ≠ j ∨ G (false,i,v,q,s.1,[],r.2.1) = true))

def spayments (W : System) (b : PayCheck) (i : ℕ) (v : Round) (s : SLedger) (j t : ℕ) :=
  (sslots s.2 j).flatMap (fun h => spayList W b i v s.1 (s.2.map Prod.snd) h t)

def sadvance (W : System) (G : Check) (a : Program) (b : PayCheck) (i : ℕ) (v : Round) (t : ℕ) (s : SLedger) : SLedger :=
  let j := t.unpair.1
  let q := (response W a i v t j).getD []
  (spayments W b i v s j t ++ s.1,purge W a i v (t+1) (if (response W a i v t j).isSome then renew W G i v s j t q else s.2))

def sreplay (W : System) (G : Check) (a : Program) (b : PayCheck) (i : ℕ) (v : Round) : ℕ → SLedger
  | 0 => ([],[])
  | t+1 => sadvance W G a b i v t (sreplay W G a b i v t)

def strials (W : System) (r : SRecord) : Event := fun i v y => ∃ t j h, (j,h) ∈ (r i v t).2 ∧
  seligible W i v (r i v t).1 ((r i v t).2.map Prod.snd) h y

theorem scuts_mono (W : System) (G : Check) (a : Program) (b : PayCheck) (i : ℕ) (v : Round) :
    ∀ n t, n ≤ t → ∀ y ∈ (sreplay W G a b i v n).1, y ∈ (sreplay W G a b i v t).1 := by
  intro n t ht y hy
  induction ht with
  | refl => exact hy
  | step h ih => exact List.mem_append_right _ ih

end

end UniversalPrior.Masked
