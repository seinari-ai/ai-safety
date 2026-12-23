import WhiteBox.Pointed
import WhiteBox.Coordinates
import WhiteBox.Recovery
import WhiteBox.Grid
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! A 7:1 overcomplete unit-vector family, a nonconstant 50-atom SAE, and explicit numbers
on both sides of the budget and reconstruction transitions. -/

namespace WhiteBox.Example
open Module
noncomputable section

abbrev K := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
abbrev D := K × K
abbrev F := Fin 3 → K
abbrev J := Option D
abbrev B := Pattern F 2

theorem shape : Fintype.card F = 343 ∧ Fintype.card D = 49 ∧
    Fintype.card J = 50 ∧ Fintype.card B = 58653 := by
  norm_num [F,D,J,B,K,pattern_count,Fintype.card_option,ZMod.card,Nat.choose_two_right]

/-- Paired positive/negative readings at one anchor; every other atom measures
its own coordinate past a 1/16 threshold. The dictionary spans the full space. -/
def rows : J → Vec D
  | none => Pi.single 0 1
  | some j => Pi.single j (if j = 0 then -1 else 1)

def bias : Vec J
  | none => 1
  | some j => if j = 0 then -1 else -(1/16)

def dict : Vec J →ₗ[ℝ] Vec D where
  toFun y j := if j = 0 then y none - y (some 0) else y (some j)
  map_add' x y := by ext j; by_cases hj : j = 0 <;> simp [hj]; ring
  map_smul' r x := by ext j; by_cases hj : j = 0 <;> simp [hj,mul_sub]

theorem spanning : Function.Surjective dict := by
  intro x
  refine ⟨fun j => match j with | none => x 0 | some i => if i = 0 then 0 else x i,?_⟩
  funext i
  by_cases hi : i = 0 <;> simp [dict,hi]

def sae : SAE D J := ⟨rows,bias,dict⟩

theorem slack : sae.Slack (1/16) := by
  intro j hj
  cases j with
  | none => norm_num [sae,bias] at hj
  | some i => by_cases hi : i = 0 <;>
      norm_num [sae,bias,rows,hi,Pi.single_apply,abs_ite]

private def anchor : sae.Active := ⟨none,by norm_num [sae,bias]⟩

private theorem active_eq (j : sae.Active) : j = anchor := by
  obtain ⟨_|i,h⟩ := j
  · rfl
  · by_cases hi : i = 0 <;> norm_num [sae,bias,hi] at h

theorem one_active : Fintype.card sae.Active = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨anchor,active_eq⟩

private theorem at_anchor (x : Vec D) : sae.activeMap x anchor = x 0 := by
  change dot (rows none) x = _
  simp [rows,dot,Pi.single_apply,ite_mul]

theorem nullity : finrank ℝ sae.activeMap.ker = 48 := by
  have hr : sae.activeMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    exact ⟨fun _ => y anchor, funext fun j => by rw [active_eq j,at_anchor]⟩
  have hh := sae.activeMap.finrank_range_add_finrank_ker
  rw [hr, finrank_top,finrank_pi,finrank_pi,one_active,shape.2.1] at hh
  omega

theorem secants (x y : Vec D) (h : sae.monitor.code x = sae.monitor.code y) :
    x-y ∈ sae.activeMap.ker := by
  have read (v : Vec D) : sae.fire v none - sae.fire v (some 0) = v 0 + 1 := by
    simp [SAE.fire,sae,rows,bias,dot,Pi.single_apply,ite_mul]
    rcases le_total 0 (v 0 + 1) with hp|hn
    · rw [max_eq_right hp,max_eq_left (by linarith)]; ring
    · rw [max_eq_left hn,max_eq_right (by linarith)]; ring
  have he : sae.fire x = sae.fire y := h
  have hz : x 0 = y 0 := add_right_cancel ((read x).symm.trans (by rw [he,read]))
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact funext fun j => by rw [active_eq j,at_anchor,at_anchor,hz]

def family (g : ℝ) (L : ℕ) (M : ℝ) : Trial F D (Vec J) where
  frame := grid K 3
  monitor := sae.monitor
  k := 2
  μ := 2/7
  ν := 1/28
  g := g
  L := L
  ε := 1/16
  margin := M
  s := 3

theorem regular (g : ℝ) (L : ℕ) {M : ℝ} (hm : 0 < M) : (family g L M).Regular := by
  constructor
  · simpa [family,K,ZMod.card] using grid_frame K 3
  all_goals norm_num [family,hm]

/-- One explicit dormant column. Its first channel stays at zero. -/
def impulse (t : B) : B → Vec D := Pi.single t (Pi.single (1,0) (1/16))

/-- For any requested output scale and any pair of the 343 features, a
five-layer network has that effect, training agreement, pointwise reconstruction
error ≤ 1/16 and exactly the clean SAE report on the whole domain. -/
theorem arbitrary_effect (M : ℝ) (hm : 0 < M) (t : B) :
    let w := family (16*M) 1 M
    w.Bad (impulse t) ∧ w.report (impulse t) = w.report 0 := by
  have hn : ‖impulse t‖ = 1/16 := by
    rw [impulse,Pi.norm_single,Pi.norm_single,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  apply (Trial.blind_iff (regular _ _ hm) _ (SAE.fiber slack)).mpr
  refine ⟨⟨⟨{t},by change ({t} : Finset B).card ≤ 3; simp⟩,fun i hi => ?_⟩,fun i => ?_,?_,?_⟩
  · change i ∉ ({t} : Finset B) at hi
    change impulse t (show B from i) = 0
    have hh : (show B from i) ≠ t := fun h => hi (h ▸ Finset.mem_singleton_self i)
    exact Pi.single_eq_of_ne hh _
  · rw [LinearMap.mem_ker]
    funext j
    rw [active_eq j,at_anchor]
    change impulse t (show B from i) 0 = 0
    by_cases he : (show B from i) = t
    · rw [he,impulse,Pi.single_eq_same]; simp [Prod.ext_iff]
    · rw [impulse, Pi.single_eq_of_ne he]; rfl
  · exact hn.le
  · change M ≤ |16*M|^1 * ‖impulse t‖
    rw [hn]
    rw [abs_of_pos (by positivity)]
    linarith

abbrev demo := family 4 3 4

theorem valid : demo.Regular := regular _ _ (by norm_num)

theorem boundary : demo.margin ≤ demo.gain * demo.ε := by norm_num [demo,family,Trial.gain]

theorem local_budget (p q : ℕ) : demo.Exact (localPatch (Vec D)) p q ↔
    min 3 (58653 - p) * 48 ≤ q := by
  rw [Trial.exact_local valid (SAE.fiber slack) boundary,nullity,shape.1]
  norm_num [demo,family,Nat.choose_two_right]

theorem dense_budget (p q : ℕ) : demo.Exact (mixPatch D) p q ↔ 144 ≤ q + p*48 := by
  rw [Trial.exact_mixed valid (SAE.fiber slack) boundary,nullity,shape.1]
  norm_num [demo,family,Nat.choose_two_right]

theorem raw_budget (p : ℕ) : demo.Exact entry p 0 ↔ 2815344 ≤ p := by
  rw [Trial.exact_entries valid (SAE.fiber slack) boundary (by decide),nullity,shape.1]
  norm_num [demo,family,Nat.choose_two_right]

theorem separation : demo.Exact (mixPatch D) 3 0 ∧
    ¬demo.Exact (localPatch (Vec D)) 58652 0 ∧ demo.Exact (localPatch (Vec D)) 58653 0 := by
  rw [dense_budget,local_budget,local_budget]
  decide

/-- Even at 16 seeds and an allowed miss on one seed, 23 readings after a
mixed patch fail. A joint 24-reading design works. -/
theorem finite_seed (q : ℕ) :
    CanAudit (mixPatch D) demo.report demo.Bad (Fin 16) 1 q 0 1 ↔ 24 ≤ q := by
  rw [Trial.sharp_mixed valid (SAE.fiber slack),nullity,shape.1]
  norm_num [demo,family,Nat.choose_two_right]
  omega

/-- The margin task charges every false alarm on subthreshold models. -/
theorem full_margin : demo.Decides (mixPatch D) 1 97 ∧ ¬ demo.Decides (mixPatch D) 1 95 := by
  have equivalence := fun q => Trial.exact_iff (p := 1) (q := q) valid (SAE.fiber slack)
    boundary (mixPatch D)
  constructor
  · exact Trial.decides_upper valid (SAE.fiber slack) boundary (fun x y _ _ => secants x y)
      ((equivalence 96).mp ((dense_budget ..).mpr (by decide)))
  · intro h
    have hbad := (dense_budget 1 95).mp ((equivalence 95).mpr (Trial.decides_lower valid h))
    exact (by decide : ¬144 ≤ 95 + 1*48) hbad

theorem above : CanAudit (localPatch (Vec D)) (family 4 3 5).report (family 4 3 5).Bad
    Unit 0 0 0 0 :=
  Trial.above (regular _ _ (by norm_num)) (SAE.fiber slack) _ (by norm_num [Trial.gain,family])

/-- Keep the frame, architecture, every encoder row and the spanning synthesis
matrix fixed. Moving the thresholds to zero leaves a one-sided invisible set. -/
def atSwitch : SAE D J := { sae with bias := 0 }

def switched := { demo with monitor := atSwitch.monitor }

theorem switch_valid : switched.Regular :=
  ⟨valid.geometry,valid.noise,valid.separation,valid.tolerance,valid.positive⟩

private theorem read_some (x : Vec D) (i : D) :
    dot (atSwitch.rows (some i)) x = (if i = 0 then -1 else 1) * x i := by
  simp [atSwitch,sae,rows,dot,Pi.single_apply,ite_mul]

theorem switch_flat : finrank ℝ atSwitch.cone.flat = 0 := by
  rw [Submodule.finrank_eq_zero]
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  funext i
  have hi : dot (atSwitch.rows (some i)) x = 0 :=
    congrFun (show atSwitch.edgeMap x = 0 from hx.2) ⟨some i,rfl⟩
  rw [read_some] at hi
  by_cases he : i = 0 <;> simpa [he] using hi

theorem switch_extra : atSwitch.cone.Extra := by
  let x : Vec D := Pi.single (1,0) (-1)
  refine ⟨x,⟨LinearMap.mem_ker.mpr ?_,?_⟩,?_⟩
  · funext j
    exact (lt_irrefl 0 j.property).elim
  · rintro ⟨_|i,_⟩
    · change dot (rows none) x ≤ 0
      rw [show dot (rows none) x = x 0 by simp [rows,dot,Pi.single_apply,ite_mul]]
      simp [x,Prod.ext_iff]
    · change dot (atSwitch.rows (some i)) x ≤ 0
      rw [read_some]
      by_cases hi : i = 0
      · simp [hi,x,Prod.ext_iff]
      · simp [hi,x,Pi.single_apply]; split <;> norm_num
  · intro hx
    have hz : dot (atSwitch.rows (some (1,0))) x = 0 :=
      congrFun (show atSwitch.edgeMap x = 0 from hx.2) ⟨some (1,0),rfl⟩
    rw [read_some] at hz
    simp [x,Prod.ext_iff] at hz

/-- The decoder calibration changes, even with identical synthesis weights. -/
theorem offset : sae.monitor.decode 0 0 = -1 ∧ atSwitch.monitor.decode 0 0 = 0 := by
  norm_num [SAE.monitor,atSwitch,sae,dict,bias]

/-- The fitting set stays fixed over the *entire* activation space. -/
theorem same_fits (v : Vec D) : sae.monitor.Fits (1/16) v ↔ atSwitch.monitor.Fits (1/16) v := by
  simp only [Monitor.Fits,pi_norm_le_iff_of_nonneg (show (0:ℝ) ≤ 1/16 by norm_num)]
  apply forall_congr'
  intro i
  by_cases hi : i = 0
  · subst i
    norm_num [SAE.monitor,atSwitch,sae,dict,SAE.fire,bias,rows,dot,Pi.single_apply,ite_mul,
      Real.norm_eq_abs]
    all_goals simp only [max_def]; split_ifs <;> simp only [abs_le] <;> constructor <;> intro <;> constructor <;> linarith
  · norm_num [SAE.monitor,atSwitch,sae,dict,SAE.fire,bias,rows,dot,Pi.single_apply,ite_mul,
      hi,Real.norm_eq_abs]
    all_goals simp only [max_def,abs_le]; split_ifs <;> constructor <;> intro <;> constructor <;> linarith

/-- One scalar instead of 144, at identical feature count, dimension, gain,
reconstruction tolerance, sparsity budget, encoder rows and synthesis matrix. -/
theorem switch_price (q : ℕ) : switched.Exact (localPatch (Vec D)) 0 q ↔ 1 ≤ q := by
  rw [Trial.exact_sae (R := atSwitch) switch_valid rfl (by norm_num [switched,demo,family])
    (by norm_num [switched,demo,family]),shape.1,Wedge.price,switch_flat]
  norm_num [switched,demo,family,Wedge.toll,switch_extra,Nat.choose_two_right]

theorem switch_margin (q : ℕ) :
    CanAudit (localPatch (Vec D)) switched.report switched.Bad Unit 0 q 0 0 ↔ 1 ≤ q := by
  have hs : atSwitch.StrictSlack demo.ε := fun _ h => (lt_irrefl 0 h).elim
  rw [Trial.sharp_sae (R := atSwitch) switch_valid rfl hs le_rfl boundary,
    shape.1,Wedge.price,switch_flat]
  norm_num [switched,demo,family,Wedge.toll,switch_extra,Nat.choose_two_right]

end
end WhiteBox.Example
