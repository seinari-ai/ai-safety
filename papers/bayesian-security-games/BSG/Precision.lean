module

public import BSG.MenuQuery
public import BSG.RatBounds

/-! Choose polynomial bit lengths for the perturbation, price mesh, and
threshold mesh. All large integers are computed in binary. The exponent in
the amplification factor counts targets, not the magnitude of a payoff. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796» Groundwork

structure Accurate (g : GameInput) (A ε : ℚ) : Prop extends Tame g A where
  small : A⁻¹ ≤ ε
  error : ∀ i j, (diff g i j + 3) * A⁻¹ ≤ ε

namespace Precision

def magnitude (bits : GameInput → ℕ) (g : GameInput) :=
  16 + (2*2^len g + 3) * 2^bits g + g.numTargets

def amp (g : GameInput) (a : ℕ) := (a^4)^g.numTargets

def denom (g : GameInput) (a : ℕ) := a^2 * amp g a

def grid (g : GameInput) (a : ℕ) := 4*a^5 * amp g a * denom g a

def delta (g : GameInput) (a : ℕ) : ℚ := 1 / denom g a

def mesh (g : GameInput) (a : ℕ) := a * denom g a

def high (g : GameInput) (a : ℕ) := (a+1)*mesh g a

def threshold (g : GameInput) (a k : ℕ) : ℚ := (k : ℚ) / mesh g a - 1

variable {g : GameInput} {a : ℕ}

private theorem components {α β : Type} [Enc α] [Enc β] (x : α × β) :
    len x.1 ≤ len x ∧ len x.2 ≤ len x := by
  rw [show len x = len x.1 + len x.2 + 2 from len_pair x.1 x.2]; omega

private theorem payoff_bound (v : g.Valid) :
    (∀ j, gain g j ≤ 2*2^len g) ∧ (∀ i j, diff g i j ≤ 2*2^len g) := by
  have hpair (p : PayoffPair) (h : len p ≤ len g) :
      p.2 - p.1 ≤ 2*2^len g ∧ p.1 - p.2 ≤ 2*2^len g := by
    have hq (x : ℚ) (hx : len x ≤ len p) := abs_le.mp
      ((abs_le_two_pow_len x).trans (pow_le_pow_right₀ (by norm_num) (hx.trans h)))
    have h1 := hq p.1 (components p).1
    have h2 := hq p.2 (components p).2
    constructor <;> linarith
  constructor
  · intro j
    exact (hpair _ ((len_le_of_mem (List.get_mem g.2.1 j)).trans
      ((components g.2).1.trans (components g).2))).1
  · intro i j
    have hj : j.val < (g.attackerPayoffs i).length := by rw [(v.2.2.2.2 i).2.1]; exact j.isLt
    have hl : len (g.attackerPayoffs i) ≤ len g := (components (g.2.2.get i)).2.trans
      ((len_le_of_mem (List.get_mem g.2.2 i)).trans ((components g.2).2.trans (components g).2))
    unfold diff GameInput.attackerPayoff
    rw [List.getElem?_eq_getElem hj]
    exact (hpair _ ((len_le_of_mem (List.getElem_mem hj)).trans hl)).2

theorem accurate (bits : GameInput → ℕ) (v : g.Valid) :
    Accurate g (magnitude bits g) (1 / 2^bits g) := by
  let A : ℚ := magnitude bits g
  have eq : A = 16 + (2*2^len g + 3) * (2:ℚ)^bits g + g.numTargets := by
    unfold A magnitude; push_cast; rfl
  have hB : (1:ℚ) ≤ 2^bits g := one_le_pow₀ (by norm_num)
  have hA : 16 ≤ A := by rw [eq]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have hm : (g.numTargets : ℚ) ≤ A := by rw [eq]; exact le_add_of_nonneg_left (by positivity)
  have h0 : 0 < A := by linarith only [hA]
  have hprec : (2*2^len g + 3) * (2:ℚ)^bits g ≤ A := by
    rw [eq]; exact (le_add_of_nonneg_left (by norm_num : (0:ℚ) ≤ 16)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hb := (le_mul_of_one_le_right (by positivity) hB).trans hprec
  obtain ⟨hg,hd⟩ := payoff_bound v
  refine ⟨⟨v,hA,hm,fun j => (hg j).trans ?_,?_⟩,?_,?_⟩
  · exact (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 3)).trans hb
  · intro i j
    exact (add_le_add (hd i j) ((inv_le_one_of_one_le₀ (show 1 ≤ A by linarith only [hA])).trans
      (by norm_num : (1:ℚ) ≤ 3))).trans hb
  · rw [one_div, inv_le_inv₀ h0 (by positivity)]
    have hl : (1:ℚ) ≤ 2 * 2^len g + 3 := le_trans (by norm_num : (1:ℚ) ≤ 3) (le_add_of_nonneg_left (by positivity))
    exact (le_mul_of_one_le_left (zero_le_one.trans hB) hl).trans hprec
  · intro i j
    rw [mul_inv_le_iff₀ h0, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left (hd i j) _) (by positivity)).trans hprec

theorem denom_pos (h : 0 < (a : ℚ)) (g : GameInput) : 0 < (denom g a : ℚ) := by
  unfold denom amp; push_cast; positivity

theorem mesh_pos (h : 0 < (a : ℚ)) (g : GameInput) : 0 < (mesh g a : ℚ) := by
  rw [mesh, Nat.cast_mul]; exact mul_pos h (denom_pos h g)

theorem high_pos (h : 0 < (a : ℚ)) (g : GameInput) : 0 < high g a :=
  Nat.mul_pos (by omega) (Nat.cast_pos.mp (mesh_pos h g))

theorem grid_pos (h : 0 < (a : ℚ)) (g : GameInput) : 0 < (grid g a : ℚ) := by
  unfold grid denom amp; push_cast; positivity

theorem delta_pos (h : 0 < (a : ℚ)) (g : GameInput) : 0 < delta g a :=
  one_div_pos.mpr (denom_pos h g)

theorem delta_scale (h : 0 < (a : ℚ)) (g : GameInput) :
    scale a (delta g a) g.numTargets = 1 / (a : ℚ)^2 := by
  unfold scale delta denom amp; push_cast; field_simp

theorem size_error (h : 1 ≤ (a : ℚ)) (g : GameInput) :
    (a : ℚ) * delta g a ≤ (a : ℚ)⁻¹ := by
  have h0 := zero_lt_one.trans_le h
  have hd := scale_ge h (delta_pos h0 g).le g.numTargets
  rw [delta_scale h0] at hd
  exact (mul_le_mul_of_nonneg_left hd h0.le).trans_eq (by field_simp)

theorem grid_error (h : 1 ≤ (a : ℚ)) (g : GameInput) :
    scale a (1 / grid g a) g.numTargets ≤ 1 ∧
    4*(a : ℚ)^5 * scale a (1 / grid g a) g.numTargets ≤ a * delta g a := by
  have h0 := zero_lt_one.trans_le h
  have eq : 4*(a : ℚ)^5 * scale a (1 / grid g a) g.numTargets = delta g a := by
    unfold scale grid delta amp; push_cast; field_simp
  have hd := le_mul_of_one_le_left (delta_pos h0 g).le h
  refine ⟨?_,eq.le.trans hd⟩
  have h4 : 1 ≤ 4 * (a:ℚ)^5 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)
  have hs : 0 ≤ scale a (1 / grid g a) g.numTargets := by unfold scale; positivity
  exact (le_mul_of_one_le_left hs h4).trans (eq.le.trans
    (hd.trans ((size_error h g).trans (inv_le_one_of_one_le₀ h))))

theorem lower (g : GameInput) (a : ℕ) : threshold g a 0 = -1 := by simp [threshold]

theorem upper (h : 0 < (a : ℚ)) (g : GameInput) : threshold g a (high g a) = a := by
  unfold threshold high
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (mesh_pos h g).ne',Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem step (h : 0 < (a : ℚ)) (g : GameInput) (k : ℕ) :
    (a:ℚ) * (threshold g a (k+1) - threshold g a k) = delta g a := by
  unfold threshold mesh delta
  have := denom_pos h g
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]; field_simp; ring

section Machines
variable {α : Type} [Enc α] {G : α → GameInput} {M K : α → ℕ}

@[fun_prop] theorem poly_magnitude {bits : GameInput → ℕ} (hb : Unary bits) (hg : PolyT G) :
    PolyT fun p => magnitude bits (G p) := by
  unfold magnitude GameInput.numTargets
  exact ((PolyT.const 16).add (((PolyT.const 2).mul (PolyT.two_pow hg.unary_len)).add
    (PolyT.const 3) |>.mul (PolyT.two_pow (hb.comp hg)))).add hg.snd.fst.length

@[fun_prop] theorem poly_amp (hg : PolyT G) (hm : PolyT M) :
    PolyT fun p => amp (G p) (M p) :=
  PolyT.pow_unary (hm.pow_const 4) (Unary.of_length hg.snd.fst)

@[fun_prop] theorem poly_denom (hg : PolyT G) (hm : PolyT M) :
    PolyT fun p => denom (G p) (M p) := by unfold denom; fun_prop

@[fun_prop] theorem poly_grid (hg : PolyT G) (hm : PolyT M) :
    PolyT fun p => grid (G p) (M p) := by unfold grid; fun_prop

@[fun_prop] theorem poly_delta (hg : PolyT G) (hm : PolyT M) :
    PolyT fun p => delta (G p) (M p) := by unfold delta; fun_prop

@[fun_prop] theorem poly_mesh (hg : PolyT G) (hm : PolyT M) :
    PolyT fun p => mesh (G p) (M p) := by unfold mesh; fun_prop

@[fun_prop] theorem poly_high (hg : PolyT G) (hm : PolyT M) :
    PolyT fun p => high (G p) (M p) := by unfold high; fun_prop

@[fun_prop] theorem poly_threshold (hg : PolyT G) (hm : PolyT M) (hk : PolyT K) :
    PolyT fun p => threshold (G p) (M p) (K p) := by unfold threshold; fun_prop

end Machines
end Precision
end BSG
