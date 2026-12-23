import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A finite linear obstruction on any product of unit intervals

A portfolio is a sum of single margins times nonnegative multiples of words
in `X i` and `1-X i`. In particular one never needs products of two margins.
Variables and constraints may both be infinite. No separation oracle, topology
on the index set, or a priori degree bound enters the certificate.
-/
noncomputable section
namespace Capacity
open MvPolynomial Set

abbrev Poly (ι : Type) := MvPolynomial ι ℝ
variable {ι : Type} {S K : Set (Poly ι)} {p q : Poly ι}

inductive Portfolio (S : Set (Poly ι)) : Poly ι → Prop
  | cash : Portfolio S 1
  | ticket {p : Poly ι} : p ∈ S → Portfolio S p
  | add {p q : Poly ι} : Portfolio S p → Portfolio S q → Portfolio S (p + q)
  | scale {r : ℝ} {p : Poly ι} : 0 ≤ r → Portfolio S p → Portfolio S (C r * p)
  | hit (i : ι) {p : Poly ι} : Portfolio S p → Portfolio S (p * X i)
  | miss (i : ι) {p : Poly ι} : Portfolio S p → Portfolio S (p * (1 - X i))

theorem Portfolio.sound {x : ι → ℝ} (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (hs : ∀ f ∈ S, 0 ≤ eval x f) (h : Portfolio S p) : 0 ≤ eval x p := by
  induction h with
  | cash => simp
  | ticket ht => exact hs _ ht
  | add _ _ ha hb => simpa using add_nonneg ha hb
  | scale hr _ ha => simpa using mul_nonneg hr ha
  | hit i _ ha => simpa using mul_nonneg ha (hx i).1
  | miss i _ ha => simpa using mul_nonneg ha (sub_nonneg.mpr (hx i).2)

namespace Box

structure Cone (K : Set (Poly ι)) : Prop where
  one : 1 ∈ K
  add : ∀ {p q}, p ∈ K → q ∈ K → p + q ∈ K
  scale : ∀ {r : ℝ} {p}, 0 ≤ r → p ∈ K → C r * p ∈ K
  hit : ∀ (i : ι) {p}, p ∈ K → p * X i ∈ K
  miss : ∀ (i : ι) {p}, p ∈ K → p * (1 - X i) ∈ K

def Proper (K : Set (Poly ι)) : Prop := Cone K ∧ -1 ∉ K

theorem Cone.const (h : Cone K) {r : ℝ} (hr : 0 ≤ r) : C r ∈ K := by
  simpa using h.scale hr h.one

theorem Proper.ge (h : Proper K) {r : ℝ} (hr : C r ∈ K) : 0 ≤ r := by
  by_contra! hr'
  have hu := h.1.scale (show 0 ≤ -1 / r by exact div_nonneg_of_nonpos (by norm_num) hr'.le) hr
  rw [← map_mul, div_mul_cancel₀ _ hr'.ne] at hu
  exact h.2 (by simpa using hu)

theorem extend (h : Proper K) : ∃ L, K ⊆ L ∧ Maximal Proper L := by
  refine zorn_subset_nonempty {L | Proper L} ?_ K h
  intro s hs hc hne
  obtain ⟨A,hA⟩ := hne
  refine ⟨⋃₀ s,⟨⟨subset_sUnion_of_mem hA (hs hA).1.one, ?_, ?_, ?_, ?_⟩, ?_⟩,
    fun _ hL => subset_sUnion_of_mem hL⟩
  · rintro _ _ ⟨B,hB,hp⟩ ⟨D,hD,hq⟩
    obtain ⟨E,hE,hBE,hDE⟩ := hc.directedOn _ hB _ hD
    exact ⟨E,hE,(hs hE).1.add (hBE hp) (hDE hq)⟩
  · rintro _ _ hr ⟨B,hB,hp⟩; exact ⟨B,hB,(hs hB).1.scale hr hp⟩
  · rintro i _ ⟨B,hB,hp⟩; exact ⟨B,hB,(hs hB).1.hit i hp⟩
  · rintro i _ ⟨B,hB,hp⟩; exact ⟨B,hB,(hs hB).1.miss i hp⟩
  · rintro ⟨B,hB,hp⟩; exact (hs hB).2 hp

/-- Multipliers preserving a fixed cone. This larger multiplier class is
used inside the proof of maximality, never in the obstruction. -/
def Acts (K : Set (Poly ι)) (b : Poly ι) := ∀ a ∈ K, a * b ∈ K

def insertMargin (K : Set (Poly ι)) (p : Poly ι) : Set (Poly ι) :=
  {f | ∃ a ∈ K, ∃ b, Acts K b ∧ f = a + p*b}

theorem insert_sub (h : Cone K) (p : Poly ι) : K ⊆ insertMargin K p := by
  intro a ha
  refine ⟨a,ha,0,?_,by ring⟩
  intro f _; simpa using h.const (le_refl (0:ℝ))

theorem insert_cone (h : Cone K) (p : Poly ι) : Cone (insertMargin K p) where
  one := insert_sub h p h.one
  add := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨_,h.add ha hc,b+d,?_,by ring⟩
    intro f hf; rw [mul_add]; exact h.add (hb _ hf) (hd _ hf)
  scale := by
    rintro r _ hr ⟨a,ha,b,hb,rfl⟩
    refine ⟨_,h.scale hr ha,C r*b,?_,by ring⟩
    intro f hf; rw [mul_left_comm]; exact h.scale hr (hb _ hf)
  hit := by
    rintro i _ ⟨a,ha,b,hb,rfl⟩
    refine ⟨_,h.hit i ha,b*X i,?_,by ring⟩
    intro f hf; rw [← mul_assoc]; exact h.hit i (hb _ hf)
  miss := by
    rintro i _ ⟨a,ha,b,hb,rfl⟩
    refine ⟨_,h.miss i ha,b*(1-X i),?_,by ring⟩
    intro f hf; rw [← mul_assoc]; exact h.miss i (hb _ hf)

theorem refusal (h : Maximal Proper K) (hp : p ∉ K) :
    ∃ a ∈ K, ∃ b, Acts K b ∧ (-1:Poly ι) = a + p*b := by
  by_contra hn
  have ht := h.2 (y:=insertMargin K p) ⟨insert_cone h.1.1 p,hn⟩ (insert_sub h.1.1 p)
  apply hp; apply ht
  exact ⟨0,by simpa using h.1.1.const (le_refl (0:ℝ)),1,fun a ha => by simpa using ha,by ring⟩

/-- A cone and its negative meet in an ideal: both signed constants and
multiplication by an indeterminate preserve the intersection. -/
def Null (K : Set (Poly ι)) (p : Poly ι) := p ∈ K ∧ -p ∈ K

theorem Null.add (h : Cone K) (hp : Null K p) (hq : Null K q) : Null K (p+q) :=
  ⟨h.add hp.1 hq.1,by simpa [neg_add,add_comm] using h.add hp.2 hq.2⟩

theorem Null.mul (h : Cone K) (hp : Null K p) (q : Poly ι) : Null K (q*p) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rcases le_total 0 r with hr|hr
    · exact ⟨h.scale hr hp.1, by simpa using h.scale hr hp.2⟩
    · exact ⟨by simpa using h.scale (neg_nonneg.mpr hr) hp.2,
        by simpa using h.scale (neg_nonneg.mpr hr) hp.1⟩
  | add f g hf hg => rw [add_mul]; exact Null.add h hf hg
  | mul_X f i hf =>
    rw [mul_right_comm]; exact ⟨h.hit i hf.1, by simpa using h.hit i hf.2⟩

/-- The two refusals would cancel their unknown term. The remaining
multiplier then lies in the null ideal. -/
theorem sign (h : Maximal Proper K) (p : Poly ι) : p ∈ K ∨ -p ∈ K := by
  by_contra! hn
  obtain ⟨a,ha,b,hb,h1⟩ := refusal h hn.1
  obtain ⟨c,hc,d,hd,h2⟩ := refusal h hn.2
  have H := h.1.1
  have em : a*d+c*b+d = -b := by linear_combination -d * h1 - b * h2
  have e := H.add (H.add (hd _ ha) (hb _ hc)) (show d ∈ K by simpa using hd _ H.one)
  rw [em] at e
  have nb : Null K b := ⟨by simpa using hb _ H.one,e⟩
  exact h.1.2 (h1.symm ▸ H.add ha (Null.mul H nb p).1)

def relaxed (K : Set (Poly ι)) := {p | ∀ ε : ℝ, 0 < ε → p+C ε ∈ K}

theorem closed (h : Maximal Proper K) : relaxed K ⊆ K := by
  have H := h.1.1
  have hs : K ⊆ relaxed K := fun _ hp ε he => H.add hp (H.const he.le)
  apply h.2 _ hs
  refine ⟨⟨hs H.one, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p q hp hq ε he
    have f := H.add (hp (ε/2) (by positivity)) (hq (ε/2) (by positivity))
    rwa [show p+C (ε/2)+(q+C (ε/2)) = p+q+C ε by
      rw [add_add_add_comm, ← map_add, add_halves]] at f
  · intro r p hr hp ε he
    rcases hr.eq_or_lt with rfl | hr
    · simpa using H.const he.le
    have f := H.scale hr.le (hp (ε/r) (div_pos he hr))
    rwa [mul_add,← map_mul,mul_div_cancel₀ _ hr.ne'] at f
  · intro i p hp ε he
    have f := H.add (H.hit i (hp ε he)) (H.miss i (H.const he.le))
    convert f using 1; ring
  · intro i p hp ε he
    have f := H.add (H.miss i (hp ε he)) (H.hit i (H.const he.le))
    convert f using 1; ring
  · intro hn
    have u := hn (1/2) (by norm_num)
    have v : C ((-1:ℝ)+1/2) ∈ K := by simpa using u
    linarith [h.1.ge v]

def cut (K : Set (Poly ι)) (i : ι) : Set ℝ := {r | X i - C r ∈ K}
def readout (K : Set (Poly ι)) (i : ι) : ℝ := sSup (cut K i)

theorem readout_spec (h : Maximal Proper K) (i : ι) :
    readout K i ∈ Icc (0:ℝ) 1 ∧ Null K (X i - C (readout K i)) := by
  have H := h.1.1
  have hz : 0 ∈ cut K i := by simpa [cut] using H.hit i H.one
  have hu : ∀ r ∈ cut K i, r ≤ 1 := by
    intro r hr
    have u := H.add (show X i - C r ∈ K from hr) (H.miss i H.one)
    have v : C (1-r) ∈ K := by rw [map_sub, map_one]; convert u using 1; ring
    exact sub_nonneg.mp (h.1.ge v)
  have hb : BddAbove (cut K i) := ⟨1, hu⟩
  refine ⟨⟨le_csSup hb hz,csSup_le ⟨0,hz⟩ hu⟩,closed h ?_,closed h ?_⟩
  · intro ε he
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup (s:=cut K i) ⟨0,hz⟩
      (show readout K i - ε < sSup (cut K i) from sub_lt_self _ he)
    have u := H.add (show X i - C r ∈ K from hr) (H.const (sub_nonneg.mpr hr'.le))
    rw [map_sub,map_sub] at u; convert u using 1; ring
  · intro ε he
    rcases sign h (X i - C (readout K i + ε)) with hl | hl
    · exact (not_lt.mpr (le_csSup hb (show readout K i + ε ∈ cut K i from hl))
        (lt_add_of_pos_right (readout K i) he)).elim
    · rw [map_add] at hl; convert hl using 1; ring

theorem residue (h : Maximal Proper K) (p : Poly ι) :
    Null K (p - C (eval (readout K) p)) := by
  have H := h.1.1
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hz : (0:Poly ι) ∈ K := by simpa using H.const (le_refl (0:ℝ))
    simp [Null,hz]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]; exact Null.add H hp hq
  | mul_X p i hp =>
    have f := Null.add H (Null.mul H hp (X i))
      (Null.mul H (readout_spec h i).2 (C (eval (readout K) p)))
    rw [map_mul,eval_X,map_mul]; convert f using 1; ring

theorem extract (h : Maximal Proper K) (hp : p ∈ K) : 0 ≤ eval (readout K) p := by
  apply h.1.ge
  have f := h.1.1.add hp (residue h p).2
  convert f using 1; ring

/-- Fix a maximal extension of the purely syntactic portfolio cone. -/
def completion (h : ¬ Portfolio S (-1)) := Classical.choose
  (extend (K:={p | Portfolio S p}) ⟨⟨.cash,.add,.scale,fun i => .hit i,fun i => .miss i⟩,h⟩)

theorem completion_spec (h : ¬ Portfolio S (-1)) :
    {p | Portfolio S p} ⊆ completion h ∧ Maximal Proper (completion h) :=
  Classical.choose_spec (extend (K:={p | Portfolio S p})
    ⟨⟨.cash,.add,.scale,fun i => .hit i,fun i => .miss i⟩,h⟩)

theorem quote (h : ¬ Portfolio S (-1)) (f : Poly ι) (hf : f ∈ S) :
    0 ≤ eval (readout (completion h)) f :=
  extract (completion_spec h).2 ((completion_spec h).1 (Portfolio.ticket hf))

end Box

/-- No compactness or countability conditions on the set of tickets. -/
theorem portfolio_alternative (S : Set (Poly ι)) :
    ¬ Portfolio S (-1) ↔ ∃ x : ι → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∀ f ∈ S, 0 ≤ eval x f := by
  constructor
  · intro hn
    exact ⟨Box.readout (Box.completion hn),fun i => (Box.readout_spec (Box.completion_spec hn).2 i).1,
      Box.quote hn⟩
  · rintro ⟨x,hx,hs⟩ hn
    have u := hn.sound hx hs
    norm_num at u

end Capacity
