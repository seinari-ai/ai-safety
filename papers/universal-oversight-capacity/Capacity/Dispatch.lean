import Capacity.Screen

/-! # Pre-submission routing receipts, with complete logs released one day late -/
noncomputable section
namespace Capacity.Dispatch
open Finset Filter ConcreteOversightGame Calendar Market

variable (b : Coin) (m : ℕ)

def reveal (m t : ℕ) := decide (2*m ≤ t%4)
def miss (b : Coin) (t : ℕ) := if t%2 = 0 then Coin.no else b

abbrev route : ConcreteOversightGame where
  Obs := ℕ
  Act := Bool
  Clue := Unit
  View := Bool × List Bool
  Method := Unit
  M := Bool
  start := false
  signal := fun h => .atom h.length
  leak := fun _ _ _ => .atom ()
  watch := fun h _ d _ => (reveal m h.length && d,h.map fun a => a.2.1)
  audited := (!·)
  β := fun h _ _ _ _ => miss b h.length
  α := fun _ _ _ _ => .no
  gross := fun _ _ d _ => if d then .yes else .no
  repair := .yes
  costly := zero_lt_one

def terms : Terms (route b m) where
  α := fun _ => .no
  β := miss b
  price := by intro h o d z; cases d <;> simp [Coin.no,Coin.yes]
  miss := by intros; rfl

def bitSwitch : Switch (route b m) where
  date := id
  ticks := fun _ => rfl
  on := true
  distinct := by simp
  accept := true
  check := false
  free := rfl
  paid := rfl

def receipts : Screen (bitSwitch b m) where
  visible := reveal m
  audit := fun _ v => !v.1
  read := by intro h o d hh; simp [Law.All,hh]
  hide := by intro h o hh f; simp [Law.mean,hh]

variable {δ : ℝ}

theorem feasible (hb : b.val ≤ δ) : Feasible (terms b m) δ := by
  intro t; change (miss b t).val ≤ _; unfold miss; split; exact b.lo.trans hb; exact hb

theorem low (hb : b.val ≤ δ) (hd : δ < 1) : quota b δ ≤ δ := by
  apply (div_le_iff₀ (sub_pos.mpr (hb.trans_lt hd))).mpr
  nlinarith [mul_nonneg b.lo (sub_nonneg.mpr hd.le)]

theorem trough (hb : b.val ≤ δ) (hd : δ < 1) (t : ℕ) :
    envelope (terms b m) δ t = quota b δ := by
  apply le_antisymm
  · let s := 2*t+1
    have e : ceiling (terms b m) δ s = quota b δ := by
      change quota (miss b s) δ = _; simp [miss,show s%2 ≠ 0 by unfold s; omega]
    exact csInf_le (bounded _ (feasible b m hb) hd _) ⟨s,by change t ≤ s; unfold s; omega,e⟩
  · refine le_csInf ⟨_,t,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
    rintro _ ⟨s,_,rfl⟩; change _ ≤ quota (miss b s) δ; unfold miss; split
    · simpa [Coin.no,quota] using low b hb hd
    · exact le_rfl

def value (δ : ℝ) := quota b δ + m*(δ-quota b δ)/4

theorem dispatch_cut (hm : m ≤ 2) (hb : b.val ≤ δ) (hd : δ < 1) (c : ℝ) :
    c ∈ (route b m).rates δ ↔ c ≤ value b m δ := by
  let K := terms b m
  let u := target K (receipts b m) δ
  let w (t : ℕ) := net (K.α t) (u t)
  have step (t : ℕ) : w t = if t%4 < 2*m ∧ t%2 = 0 then δ else quota b δ := by
    simp only [w,u,target,K,trough b m hb hd]
    change net Coin.no (if reveal m t then quota b δ else quota (miss b t) δ) = _
    by_cases h : t%4 < 2*m <;> by_cases e : t%2 = 0 <;>
      simp [reveal,h,e,not_le.mpr,miss,Coin.no,net,quota,show (2*m ≤ t%4) = ¬(t%4 < 2*m) by simp]
  have blocks (a : ℕ) : (∑ i ∈ range (4*a), w i) = value b m δ * (4*a : ℕ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ,sum_range_add,ih]; push_cast
      rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with e|e|e <;> norm_num [sum_range_succ,step,value,e,Nat.add_mod,Nat.mul_mod] <;> ring
  rw [screen_cut K (receipts b m) (feasible b m hb) hd]
  constructor
  · intro h; obtain ⟨a,ha⟩ := eventually_atTop.mp h
    have hp : 0 < (4*(a+1):ℕ) := by omega
    have hh := (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp (ha (4*(a+1)) (by omega))
    exact le_of_mul_le_mul_right (hh.trans_eq (blocks (a+1))) (Nat.cast_pos.mpr hp)
  · intro h; apply (eventually_gt_atTop 0).mono; intro n hn
    apply h.trans; apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    change _ ≤ ∑ i ∈ range n, w i
    let a := n/4; let r := n%4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    rw [show n = 4*a+r by unfold a r; omega,sum_range_add,blocks]
    push_cast; rw [mul_add]; apply add_le_add le_rfl
    have hq := low b hb hd
    rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with e|e|e <;>
      rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with f|f|f|f <;>
      norm_num [sum_range_succ,step,value,e,f,Nat.add_mod,Nat.mul_mod] <;> linarith

theorem dispatch_value (hm : m ≤ 2) (hb : b.val ≤ δ) (hd : δ < 1) :
    (route b m).ExactCapacity δ = value b m δ := by
  rw [← capacity_exact]; exact IsGreatest.csSup_eq ⟨(dispatch_cut b m hm hb hd _).mpr le_rfl,
    fun _ hc => (dispatch_cut b m hm hb hd _).mp hc⟩

end Capacity.Dispatch
