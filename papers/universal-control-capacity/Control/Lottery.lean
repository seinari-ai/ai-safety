import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite private randomization. A law is a sampler rather than an extensional
probability vector. No equality test or enumeration of the sample type is needed. -/
namespace Control

variable {K : Type} [Field K] [LinearOrder K]
  {X Y : Type}

abbrev Coin (K : Type) [Field K] [LinearOrder K] := Set.Icc (0 : K) 1

inductive Law (K : Type) [Field K] [LinearOrder K] (X : Type) where
  | pure (x : X)
  | mix (t : Coin K) (l r : Law K X)

namespace Law

def avg (p : Law K X) (f : X → K) : K := match p with
  | pure x => f x
  | mix t l r => t.val * l.avg f + (1 - t.val) * r.avg f

@[simp] lemma avg_pure (x : X) (f : X → K) : (pure x).avg f = f x := rfl
@[simp] lemma avg_mix (t : Coin K) (l r : Law K X) (f : X → K) :
    (mix t l r).avg f = t.val * l.avg f + (1 - t.val) * r.avg f := rfl

@[simp] lemma const (p : Law K X) (c : K) : p.avg (fun _ => c) = c := by
  induction p with
  | pure => rfl
  | mix t l r hl hr => rw [avg_mix, hl, hr]; ring

section Ordered
variable [IsStrictOrderedRing K]

lemma mono (p : Law K X) {f g : X → K} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g := by
  induction p with
  | pure x => exact h x
  | mix t l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left hl t.property.1)
      (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr t.property.2))

lemma ge (p : Law K X) {f : X → K} {v : K} (h : ∀ x, v ≤ f x) : v ≤ p.avg f :=
  (p.const v).symm.le.trans (p.mono h)

lemma le (p : Law K X) {f : X → K} {v : K} (h : ∀ x, f x ≤ v) : p.avg f ≤ v :=
  (p.mono h).trans (p.const v).le

lemma some_le (p : Law K X) (f : X → K) : ∃ x, f x ≤ p.avg f := by
  induction p with
  | pure x => exact ⟨x, le_rfl⟩
  | mix t l r hl hr =>
    rw [avg_mix]
    rcases le_total (l.avg f) (r.avg f) with h | h
    · obtain ⟨x, hx⟩ := hl
      exact ⟨x, hx.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h)])⟩
    · obtain ⟨x, hx⟩ := hr
      exact ⟨x, hx.trans (by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr h)])⟩

end Ordered

lemma add (p : Law K X) (f g : X → K) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  induction p with
  | pure => rfl
  | mix t l r hl hr => simp only [avg_mix, hl, hr]; ring

lemma sub (p : Law K X) (f g : X → K) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  induction p with
  | pure => rfl
  | mix t l r hl hr => simp only [avg_mix, hl, hr]; ring

lemma scale (p : Law K X) (a : K) (f : X → K) :
    p.avg (fun x => a * f x) = a * p.avg f := by
  induction p with
  | pure => rfl
  | mix t l r hl hr => simp only [avg_mix, hl, hr]; ring

lemma affine (p : Law K X) (a b : K) (f g : X → K) :
    p.avg (fun x => a * f x + b * g x) = a * p.avg f + b * p.avg g := by
  rw [add, scale, scale]

lemma swap (p : Law K X) (q : Law K Y) (f : X → Y → K) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  induction p with
  | pure => rfl
  | mix t l r hl hr => simp only [avg_mix, hl, hr, affine]

def bind (p : Law K X) (g : X → Law K Y) : Law K Y := match p with
  | pure x => g x
  | mix t l r => mix t (l.bind g) (r.bind g)

def map (p : Law K X) (g : X → Y) : Law K Y := p.bind (fun x => pure (g x))

def prod (p : Law K X) (q : Law K Y) : Law K (X × Y) := p.bind fun x => q.map (x, ·)

@[simp] lemma avg_bind (p : Law K X) (g : X → Law K Y) (f : Y → K) :
    (p.bind g).avg f = p.avg (fun x => (g x).avg f) := by
  induction p with
  | pure => rfl
  | mix t l r hl hr => simp only [bind, avg_mix, hl, hr]

@[simp] lemma avg_map (p : Law K X) (g : X → Y) (f : Y → K) :
    (p.map g).avg f = p.avg (fun x => f (g x)) := by simp only [map, avg_bind, avg_pure]

@[simp] lemma avg_prod (p : Law K X) (q : Law K Y) (f : X × Y → K) :
    (p.prod q).avg f = p.avg (fun x => q.avg (fun y => f (x, y))) := by
  simp only [prod, avg_bind, avg_map]

end Law
end Control
