import Capacity.Limits

/-! # Calendar examples: finite deadlines, a private bit, and operating costs -/
noncomputable section
namespace Capacity.Calendar
open Finset Filter ConcreteOversightGame Market

variable (ε : ℕ → Coin) (α β : Coin) {M : Type} [Fintype M] (m : M)

def contract : Terms (clock ε α β M m) where
  α := fun _ => α
  β := fun _ => β
  price := by intro h o d z; cases d <;> simp [Coin.no,Coin.yes]
  miss := by intros; rfl

def switch (m' : M) (hne : m' ≠ m) : Switch (clock ε α β M m) where
  date := id
  ticks := by intro h; exact rfl
  on := m'
  distinct := hne
  accept := true
  check := false
  free := rfl
  paid := rfl

variable {α β} {δ : ℝ}

/-- As soon as there is a private bit, leakage can be total on every round. -/
theorem bit_value (m' : M) (hne : m' ≠ m) (hb : β.val ≤ δ) (hd : δ < 1) :
    (clock ε α β M m).ExactCapacity δ = net α (quota β δ) := by
  let K := contract ε α β m
  let S := switch ε α β m m' hne
  have hf : Feasible K δ := fun _ => hb
  have ht : Tendsto (fun i => (K.β i).val) atTop (nhds β.val) := tendsto_const_nhds
  rw [exact_adaptive K S hf hd (convergent_flat K hf hd ht)]
  have hu : Tendsto (envelope K δ) atTop (nhds (quota β δ)) :=
    tends_envelope K hf hd (tends_ceiling K hf hd ht)
  have hn : Tendsto (fun i => net (K.α i) (envelope K δ i)) atTop (nhds (net α (quota β δ))) :=
    (tendsto_const_nhds.mul hu).sub tendsto_const_nhds
  unfold price average proceeds; simpa only [div_eq_inv_mul] using hn.cesaro.liminf_eq

/-- This is the same input law on both sides. The clock conveys no private seed. -/
theorem memory_jump {a : Coin} (ha : 0 < a.val) (hb : β.val < δ) (hd : δ < 1) :
    (game (power a 1) α β).ExactCapacity δ = -α.val ∧
    (clock (power a 1) α β Bool false).ExactCapacity δ = net α (quota β δ) ∧
    -α.val < net α (quota β δ) := by
  refine ⟨exact_divergent (power_decreasing a 1) (by rw [power_summable ha]; omega) hb.le hd,
    bit_value _ false true (by decide) hb.le hd,?_⟩
  have hq : 0 < quota β δ := div_pos (sub_pos.mpr hb) (sub_pos.mpr (hb.trans hd))
  unfold net; linarith [mul_pos (add_pos_of_pos_of_nonneg zero_lt_one α.lo) hq]

/-- Any finite terminal time, in a single fixed harmonic environment. -/
theorem finite_bill (a p : Coin) (n : ℕ) :
    ∑ i ∈ range n, bill (power a 1) (delay p (n/2)) i ≤ a.val := by
  apply (cost_to _ _ _).trans
  let k := n/2
  let u := a.val * (1/((k:ℝ)+1))
  calc
    _ ≤ ∑ _ ∈ range (n-k), u := by
      apply sum_le_sum; intro i _
      have h := power_decreasing a 1 (Nat.le_add_left k i)
      simpa only [power,u,k,Nat.cast_add_one,pow_one] using h
    _ ≤ a.val := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have h : ((n-k:ℕ):ℝ) ≤ (k:ℝ)+1 := by rw [← Nat.cast_add_one,Nat.cast_le]; unfold k; omega
      have hu : 0 ≤ u := mul_nonneg a.lo (by positivity)
      apply (mul_le_mul_of_nonneg_right h hu).trans_eq
      unfold u; field_simp

theorem finite_safety (a p : Coin) (n : ℕ) (h : blind β p.val + a.val ≤ δ)
    (rs : List Plan) (ht : rs.length = n) : exposure (power a 1) α β (delay p (n/2)) rs [] ≤ δ := by
  have hb : 0 ≤ blind β p.val := add_nonneg p.lo (mul_nonneg (sub_nonneg.mpr p.hi) β.lo)
  have hu := budget (α:=α) (ε:=power a 1) (delay p (n/2)) rs [] hb
    (fun t _ _ => delayed_blind _ _ _)
  simp only [ht,List.length_nil,zero_add] at hu
  exact hu.trans ((add_le_add le_rfl (finite_bill a p n)).trans h)

theorem finite_yield (a p : Coin) (n : ℕ) :
    net α (p.val/2) * n ≤ honestOutput (G:=game (power a 1) α β) (delay p (n/2)) n := by
  rw [delayed_output]; unfold net
  have hn : (n:ℝ) ≤ 2 * ((n-n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2 * (n-n/2) by omega)
  have h := mul_le_mul_of_nonneg_right hn (mul_nonneg (add_nonneg zero_le_one α.lo) p.lo)
  linarith

/-- Finite linear deployment does not extend to one productive controller.
The same per-round calendar, α, β and δ appear in both clauses. -/
theorem separation {a p : Coin} (ha : 0 < a.val) (hd : δ < 1)
    (h : blind β p.val + a.val ≤ δ) (hp : 0 < net α (p.val/2)) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ π : (game (power a 1) α β).Protocol,
      (∀ r : (game (power a 1) α β).Agent,
        risk π ((game (power a 1) α β).truncate r n) [] () ≤ δ) ∧ c*n ≤ honestOutput π n) ∧
    ¬ Sustainable (game (power a 1) α β) δ := by
  refine ⟨⟨_,hp,fun n => ⟨delay p (n/2),fun r => ?_,finite_yield a p n⟩⟩,?_⟩
  · exact finite_safety (α:=α) a p n h _ (by simp [truncate])
  · rw [sustainable_iff,power_law ha 1 hd]; simp

def tenth : Coin := ⟨1/10,by norm_num,by norm_num⟩
def quarter : Coin := ⟨1/4,by norm_num,by norm_num⟩
def half : Coin := ⟨1/2,by norm_num,by norm_num⟩

/-- Numerical comparisons: εₜ = 1/(10(t+1)²), risk 2/5, varying load and miss. -/
theorem prices :
    (game (power tenth 2) .no tenth).ExactCapacity (2/5) = 1/3 ∧
    (game (power tenth 2) tenth tenth).ExactCapacity (2/5) = 4/15 ∧
    (game (power tenth 2) half tenth).ExactCapacity (2/5) = 0 ∧
    (game (power tenth 2) quarter quarter).ExactCapacity (2/5) = 0 := by
  have hs := (power_summable (a:=tenth) (by norm_num [tenth]) 2).mpr (by decide)
  have h₁ := exact_summable (β:=tenth) (δ:=2/5) (α:=Coin.no) hs (by norm_num [tenth]) (by norm_num)
  have h₂ := exact_summable (β:=tenth) (δ:=2/5) (α:=tenth) hs (by norm_num [tenth]) (by norm_num)
  have h₃ := exact_summable (β:=tenth) (δ:=2/5) (α:=half) hs (by norm_num [tenth]) (by norm_num)
  have h₄ := exact_summable (β:=quarter) (δ:=2/5) (α:=quarter) hs (by norm_num [quarter]) (by norm_num)
  rw [h₁,h₂,h₃,h₄]; norm_num [net,quota,tenth,quarter,half,Coin.no]

theorem harmonic_witness :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ π : (game (power tenth 1) tenth tenth).Protocol,
      (∀ r : (game (power tenth 1) tenth tenth).Agent,
        risk π ((game (power tenth 1) tenth tenth).truncate r n) [] () ≤ 1/2) ∧
      c*n ≤ honestOutput π n) ∧ ¬ Sustainable (game (power tenth 1) tenth tenth) (1/2) := by
  exact separation (p:=quarter) (by norm_num [tenth]) (by norm_num)
    (by norm_num [blind,tenth,quarter]) (by norm_num [net,tenth,quarter])

end Capacity.Calendar
