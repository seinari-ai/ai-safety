import Pure.ObjectiveSegmentBound

/-! The worst-case minimum number of physical rows has leading coefficient
1/4 + (3/4) log(4/3), with an explicit additive bound. -/
namespace ObjectiveTransport.Envelope
open Filter Topology
noncomputable section

def needs (e : ℝ) := {k : ℕ | ∃ (X : Type) (_ : Fintype X) (f : X → Row), MarginAt f e ∧
    ∀ I : Finset X, I.card < k → FitsPanel f I}

def worst (e : ℝ) := sSup (needs e)

variable {e : ℝ}

theorem counts (he : 0 < e) (se : e ≤ 1/32) :
    ⌊coefficient / delta (e+e^2)⌋₊ + 1 ≤ worst e ∧
    worst e ≤ ⌊(coefficient+32*e)/e⌋₊ + 3 := by
  obtain ⟨X,fin,f,h,ok⟩ := segment_lower he se
  have mem : ⌊coefficient / delta (e+e^2)⌋₊ + 1 ∈ needs e :=
    ⟨X,fin,f,h,fun I sm => ok I (Nat.le_of_lt_succ sm)⟩
  have ub : ∀ k ∈ needs e, k ≤ ⌊(coefficient+32*e)/e⌋₊ + 3 := by
    rintro k ⟨Y,hY,g,hg,small⟩
    obtain ⟨I,b,fail⟩ := segment_upper g he hg
    exact le_of_not_gt fun lt => fail (small I (b.trans_lt lt))
  exact ⟨le_csSup ⟨_,ub⟩ mem,csSup_le ⟨_,mem⟩ ub⟩

theorem additive (he : 0 < e) (se : e ≤ 1/32) :
    coefficient - 10*e ≤ e*worst e ∧ e*worst e ≤ coefficient + 35*e := by
  obtain ⟨lo,up⟩ := counts he se
  have hc : 0 ≤ coefficient := by simpa [F_one] using F_mono (zero_le_one : (0:ℝ) ≤ 1)
  have bound : coefficient ≤ 1/2 := by
    unfold coefficient; linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4/3 by norm_num)]
  constructor
  · have lt := (Nat.lt_floor_add_one (coefficient / delta (e+e^2))).trans_le
      (by exact_mod_cast lo : (⌊coefficient / delta (e+e^2)⌋₊:ℝ)+1 ≤ worst e)
    rw [div_lt_iff₀ (by unfold delta; positivity)] at lt
    have de : delta (e+e^2) ≤ e*(1+20*e) := by
      have b : e+e^2 ≤ 33/32*e := by nlinarith
      unfold delta; nlinarith [pow_le_pow_left₀ (by positivity) b 2]
    have h := lt.trans_le (mul_le_mul_of_nonneg_left de (Nat.cast_nonneg _))
    by_contra! small
    linarith [mul_le_mul_of_nonneg_right (show e*(worst e:ℝ) ≤ 1/2 by linarith) he.le]
  · have c : (worst e:ℝ) ≤ (⌊(coefficient+32*e)/e⌋₊:ℝ)+3 := by exact_mod_cast up
    have floor := Nat.floor_le (show 0 ≤ (coefficient+32*e)/e by positivity)
    rw [le_div_iff₀ he] at floor
    linarith [mul_le_mul_of_nonneg_left c he.le]

theorem leading_constant : Tendsto (fun e => e*worst e) (𝓝[>] (0:ℝ))
    (𝓝 (1/4+(3/4)*Real.log (4/3))) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1/32 by norm_num),
    Ioo_mem_nhdsGT (show 0<r/35 by positivity)] with e he r'
  obtain ⟨lo,up⟩ := additive he.1 he.2
  rw [Real.dist_eq]; change |e*(worst e:ℝ)-coefficient| < r
  exact abs_lt.mpr ⟨by linarith [r'.2],by linarith [r'.2]⟩

#print axioms counts
#print axioms additive
#print axioms leading_constant
end
end ObjectiveTransport.Envelope
