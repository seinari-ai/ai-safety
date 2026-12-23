import Pure.UniversalPrior.Machine
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace UniversalPrior
open Finset
variable {k : ℕ} {x y z : Word} {a b : ℕ} {s t : State}
@[simp] theorem kid_length (k x a) : (kid k x a).length = x.length + k := by simp [kid]
theorem kid_pref (k x a) : x <+: kid k x a := List.prefix_append _ _
theorem kid_eq (ha : a < 2^k) (hb : b < 2^k) (h : kid k x a = kid k y b) : x = y ∧ a = b := by
  have ht := congrArg List.length h
  simp only [kid_length] at ht
  have he : x.length = y.length := by omega
  exact ⟨List.append_inj_left h he, bits_inj ha hb (List.append_inj_right h he)⟩

theorem aligned_prev (hz : k ∣ z.length) (hx : k ∣ x.length) (hp : z <+: kid k x a)
    (hn : z ≠ kid k x a) : z <+: x := by
  apply List.prefix_of_prefix_length_le hp (kid_pref k x a)
  have hl := hp.length_le
  rw [kid_length] at hl
  have lt : z.length < x.length + k := lt_of_le_of_ne hl (fun h => hn (hp.eq_of_length (by simpa using h)))
  have h := Nat.le_of_dvd (show 0 < x.length + k - z.length by omega)
    (Nat.dvd_sub (dvd_add hx (dvd_refl k)) hz)
  omega

theorem aligned_next (hz : k ∣ z.length) (hx : k ∣ x.length) (hp : x <+: z)
    (hn : x ≠ z) : ∃ a < 2^k, kid k x a <+: z := by
  obtain ⟨l, rfl⟩ := hp
  rw [List.length_append] at hz
  have hlen : 0 < l.length := by by_contra! h; simp [List.length_eq_zero_iff.mp (by omega : l.length = 0)] at hn
  have h : k ≤ l.length := Nat.le_of_dvd hlen ((Nat.dvd_add_right hx).mp hz)
  obtain ⟨a, ha, he⟩ := bits_surj (l.take k)
  rw [List.length_take, min_eq_left h] at ha he
  exact ⟨a,ha, by rw [kid,he,List.prefix_append_right_inj]; exact List.take_prefix ..⟩

theorem disjoint_cyl (h : ¬x <+: y) (g : ¬y <+: x) : cyl x y = 0 := by simp [cyl,h,g]

theorem paid_zero_of (D : List Word) (x : Word) (h : ∀ y ∈ D, ¬ x <+: y ∧ ¬ y <+: x) :
    paid D x = 0 := by
  induction D with
  | nil => simp
  | cons y D ih =>
    obtain ⟨h1,h2⟩ := h y (by simp)
    rw [paid_cons, disjoint_cyl h1 h2, zero_add]; exact ih fun z hz => h z (by simp [hz])

structure Tree (k : ℕ) (s : State) : Prop where
  root : [] ∈ s.1
  aligned : ∀ x ∈ s.1, k ∣ x.length
  up : ∀ x ∈ s.1, ∀ y : Word, k ∣ y.length → y <+: x → y ∈ s.1
  closed : ∀ x ∈ s.2.1, x ∈ s.1
  mark : ∀ x ∈ s.2.2, x ∈ s.2.1
  leaf : ∀ x ∈ s.1, ∀ y ∈ s.2.2, y <+: x → y = x
  prev : ∀ x a, a < 2^k → kid k x a ∈ s.1 → prior k s x a
  skip : ∀ x a, a+1 = 2^k → kid k x a ∈ s.1 → kid k x a ∉ s.2.1 → 4/(2:ℝ)^k < paid s.2.2 x
  last : ∀ x a, a < 2^k → kid k x a ∈ s.2.2 → a + 1 = 2^k
  cap : ∀ x ∈ s.1, x ∉ s.2.2 → paid s.2.2 x ≤ 5/(2:ℝ)^k
  clean : [] ∉ s.2.2

theorem Tree.mem_mark (h : Tree k s) (hx : x ∈ s.2.2) : x ∈ s.1 := h.closed _ (h.mark _ hx)
theorem Tree.unentered (h : Tree k s) (hx : x ∈ s.1) (hn : x ∉ s.2.2)
    (ha : kid k x a ∉ s.1) : paid s.2.2 (kid k x a) = 0 := by
  apply paid_zero_of
  intro y hy
  have hx' := h.aligned _ hx
  have hy' := h.aligned _ (h.mem_mark hy)
  constructor
  · exact fun hp => ha (h.up _ (h.mem_mark hy) _ (by rw [kid_length]; exact dvd_add hx' (dvd_refl k)) hp)
  · intro hp
    have hne : y ≠ kid k x a := fun he => ha (he ▸ h.mem_mark hy)
    exact hn ((h.leaf _ hx _ hy (aligned_prev hy' hx' hp hne)) ▸ hy)

theorem Tree.fresh (h : Tree k s) (hx : x ∈ s.1) (hv : visit k s x a) (z : Word)
    (hz : z ∈ s.1) : ¬ kid k x a <+: z := by
  intro hp
  exact hv.2.2.1 (h.up _ hz _ (by rw [kid_length]; exact dvd_add (h.aligned _ hx) (dvd_refl k)) hp)

theorem Tree.freeze (h : Tree k s) (hx : x ∈ s.1) (hv : visit k s x a) (z : Word)
    (hz : z ∈ s.2.1) : paid (kid k x a :: s.2.2) z = paid s.2.2 z := by
  rw [paid_cons,disjoint_cyl (hv.2.2.2 z hz) (h.fresh hx hv z (h.closed _ hz)),zero_add]

end UniversalPrior
