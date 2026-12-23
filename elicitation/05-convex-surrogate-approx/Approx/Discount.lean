import Approx.Seated
import Approx.DCG
import Approx.APFront

/-! # Raw discounted gain retains n−1 dimensions at constant error

Two complementary product laws on subsets force a spread equal to the
full discount range. A midpoint seat makes the lower bound exact.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Position
open Chain Targets Targets.Sphere

variable {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ → ℝ} {ε : ℝ}

theorem complement (x : Directions X) (a : Order X) :
    score d (Box.prob x) a + score d (Box.prob (-x)) a =
      ∑ j : Fin (Fintype.card X), d (j.val+1) := by
  simp only [score,← sum_add_distrib,← mul_add,Box.add,mul_one,total]

theorem value (x : Directions X) (b a : Order X) :
    raw X d b (Box.law x).val - raw X d a (Box.law x).val =
      score d (Box.prob x) b - score d (Box.prob x) a := by
  have he : mean (fun _ => 1) (Box.law x).val = Box.prob x := funext (Box.included _)
  rw [raw,gap,he]

variable [Nonempty X]

theorem conflict (h : 2*ε < d 1 - d (Fintype.card X)) (x : Directions X) :
    Disjoint (near (raw X d) ε (Box.law x).val) (near (raw X d) ε (Box.law (-x)).val) := by
  refine Set.disjoint_left.mpr fun a ha hb => ?_
  have hn := Fintype.card_pos (α := X)
  obtain ⟨i,hi⟩ := Box.extreme x
  obtain ⟨j,hj⟩ := Box.extreme (-x)
  have hj' : Box.prob x j = 0 := by linarith [Box.add x j]
  have hij : j ≠ i := by rintro rfl; linarith
  obtain ⟨u,_,hu⟩ := put i (j := 1) (by omega) hn a
  let b := renamed a (Equiv.swap i u)
  change seat b i = 1 at hu
  obtain ⟨v,hv,he⟩ := put j hn le_rfl b
  have hvi : i ≠ v := by
    rintro rfl
    have ht := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial X from ⟨j,i,hij⟩)
    omega
  let c := renamed b (Equiv.swap j v)
  have hc : seat c i = 1 := by rw [show c = _ from rfl,switched,Equiv.swap_apply_of_ne_of_ne hij.symm hvi,hu]
  let r := renamed c (Equiv.swap j i)
  have h₀ := ha c
  have h₁ := hb r
  rw [value] at h₀ h₁
  have hd : score d (Box.prob x) r - score d (Box.prob x) c =
      (d 1 - d (Fintype.card X)) * (0 - 1) := by
    change seat c j = _ at he
    rw [show r = _ from rfl,swap,hc,he,hj',hi]
  linarith only [h,h₀,h₁,hd,complement (d := d) x r,complement (d := d) x a]

theorem full (hε : 0 ≤ ε) (hd : ∀ k, d (k+1) < d k)
    (h : 2*ε < d 1 - d (Fintype.card X)) : dim (raw X d) hε = Fintype.card X - 1 := by
  have hn := Fintype.card_pos (α := X)
  refine le_antisymm ((minimal hε (upper (ref X) hε)).trans_eq ?_) ?_
  · simpa only [raw,count,sum_singleton,card_singleton,Nat.choose_one_right] using
      exact_size (X := X) hd (u := fun _ => 1) (fun _ => one_ne_zero) (J := {1}) (by simpa)
  simpa only [dim_coord,Bands.dim] using simplex Box.law Box.continuous
    (conflict h) (via (spec (raw X d) hε))

/-- Exact first drop when a seat carries the midpoint discount. -/
theorem first (hε : 0 ≤ ε) (hn : 2 ≤ Fintype.card X) (hd : ∀ k, d (k+1) < d k)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ Fintype.card X) (he : 2*d j = d 1 + d (Fintype.card X)) :
    dim (raw X d) hε = Fintype.card X - 1 ↔ 2*ε < d 1 - d (Fintype.card X) := by
  refine ⟨fun hs => lt_of_not_ge fun hr => ?_,full hε hd⟩
  have ha : Antitone d := (strictAnti_nat_of_succ_lt hd).antitone
  have hh := smaller (Classical.arbitrary X) hn hj hj' hε (d := d) (fun i h₁ h₂ =>
    abs_le.mpr (by constructor <;> linarith [ha h₁,ha h₂]))
  omega

open Signs

variable {k : ℕ} [Nonempty (ListK X (k+1))]

def floated (k : ℕ) [Nonempty (ListK X (k+1))] (x : Directions X) : Law (Finset X) :=
  Box.independent (Sweep.fill k x) fun _ => ⟨Sweep.nonneg _ _,min_le_left ..⟩

omit [Nonempty X] in
theorem float_continuous : Continuous (obs ∘ floated (X := X) k) := by
  exact Box.lift_continuous (p := Sweep.fill k) (fun _ _ => ⟨Sweep.nonneg _ _,min_le_left ..⟩)
    fun i => continuous_const.min (continuous_const.max ((Sweep.rise.sub continuous_const).add (Sweep.flow i)))

omit [Nonempty X] [Nonempty (ListK X (k+1))] in
theorem ahead (a : Order X) (i : X) : i ∈ AP.front a k ↔ seat a i ≤ k := by
  have hi : i ∈ a.val := (valid.mp a.property).mem_iff.mpr (by simp)
  rw [AP.front,List.mem_toFinset,List.mem_take_iff_idxOf_lt hi]; rfl

omit [Nonempty X] in
theorem protects (hn : k < Fintype.card X) (hd : Antitone d) (ht : ε < d k - d (k+1))
    {x : Directions X} {a : Order X} (ha : a ∈ near (raw X d) ε (floated k x).val) :
    Sweep.safe x (⟨AP.front a k,AP.size a hn.le⟩ : ListK X k) := by
  intro i hi he j hj
  have hi' := lt_of_not_ge (mt (ahead a i).mpr hi)
  have hj' := (ahead a j).mp hj
  by_contra! hz
  have h₀ := ha (renamed a (Equiv.swap i j))
  have hv : mean (fun _ => 1) (floated k x).val = Sweep.fill k x := funext (Box.included _)
  rw [raw,gap,hv,swap,he,le_antisymm hz (Sweep.nonneg _ _),sub_zero,mul_one] at h₀
  exact ht.not_ge ((sub_le_sub (hd hj') (hd hi')).trans h₀)

omit [Nonempty (ListK X (k+1))] in
theorem step_lower (hk : 0 < k) (hn : k < Fintype.card X) (hd : Antitone d) (hε : 0 ≤ ε)
    (ht : ε < d k - d (k+1)) : Fintype.card X-1 ≤ dim (raw X d) hε := by
  let _ : Nonempty (ListK X (k+1)) := Signs.nonempty hn
  have hc (x : Directions X) : Disjoint (near (raw X d) ε (floated k x).val)
      (near (raw X d) ε (floated k (-x)).val) :=
    Set.disjoint_left.mpr fun _ ha hb =>
      Sweep.exclusive hk (protects hn hd ht ha) (protects hn hd ht hb)
  simpa only [dim_coord,Bands.dim] using simplex (floated k) float_continuous hc (via (spec (raw X d) hε))

end ConvexReports.Approx.Position
