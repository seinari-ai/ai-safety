import Pure.ObjectiveTripleLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A direct interface to the Cohen–Pohoata–Zakharov minimum-distance
bound. Use homogeneous normals to avoid choosing a normalization. -/
namespace ObjectiveTransport.Triple
open Real Filter Topology
noncomputable section

/-- Cohen–Pohoata–Zakharov, Invent. Math. 240 (2025), Corollary 1.2. In every configuration
of one line through each point of the unit square, another point lies
within C(η) N^(-2/3+η) of one assigned line. -/
def CPZ := ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ P : Finset Point, 2 ≤ P.card →
  (∀ p ∈ P, p ∈ Margin.square) → ∀ u : Point → Point, (∀ p ∈ P, u p ≠ 0) →
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ |dot (u p) (q-p)| ≤
    √((u p).1^2+(u p).2^2)*C*(P.card:ℝ)^(-2/3+η)

theorem incidence (cpz : CPZ) : LineExponent (3/2) := by
  classical
  intro b hb
  have pos : 0 < b := by linarith
  obtain ⟨a,ab,ha⟩ := exists_between (show 1/b < 2/3 by rw [div_lt_iff₀ pos]; linarith)
  have pa := (by positivity : 0 < 1/b).trans ab
  rw [div_lt_iff₀ pos] at ab
  obtain ⟨C,hc,H⟩ := cpz (2/3-a) (by linarith)
  have t : Tendsto (fun e : ℝ => log e⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,t.eventually (eventually_ge_atTop (log 2/b)),
    t.eventually (eventually_ge_atTop (log (8*C)/(a*b-1)))] with e he large room
  change 0 < e at he
  change log 2/b ≤ log e⁻¹ at large
  change log (8*C)/(a*b-1) ≤ log e⁻¹ at room
  rw [div_le_iff₀ pos,mul_comm _ b] at large
  rw [div_le_iff₀ (by linarith)] at room
  let N := ⌊exp (b*log e⁻¹)⌋₊
  have bn : 2 ≤ N := Nat.le_floor (by push_cast; exact (log_le_iff_le_exp (by positivity)).mp large)
  have pn : 0 < N := by omega
  refine ⟨N,pn,?_,(log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (exp_pos _).le)⟩
  intro P valid lines
  by_contra! bad
  choose! u l r sep using lines
  have ne (p) (hp : p ∈ P) : u p ≠ 0 := by
    obtain ⟨q,hq,ne⟩ := Finset.exists_mem_ne (s := P) (by omega) p
    intro z; have m := sep p hp q hq ne.symm
    rw [z] at m; simp [dot] at m; linarith
  have vs (p) (hp : p ∈ P) : p ∈ Margin.square := by
    obtain ⟨s,j,k⟩ := valid p hp
    exact ⟨⟨s,by linarith⟩,j,by linarith⟩
  obtain ⟨p,hp,q,hq,neq,h⟩ := H P (by omega) vs u ne
  have norm : √((u p).1^2+(u p).2^2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by nlinarith [sq_abs (u p).1,sq_abs (u p).2,abs_nonneg (u p).1,abs_nonneg (u p).2,l p hp,r p hp]⟩
  have bound := (sep p hp q hq neq).trans (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right norm hc.le) (by positivity)))
  have pc : (0:ℝ)<P.card := by exact_mod_cast (show 0 < P.card by omega)
  have m := log_le_log (by positivity) bound
  rw [log_div he.ne' (by norm_num),log_mul (by positivity) (by positivity),log_rpow pc,log_mul (by norm_num) hc.ne'] at m
  have gt : b*log e⁻¹ < log P.card := by
    by_contra! small
    exact bad.not_ge (Nat.le_floor ((log_le_iff_le_exp pc).mp small))
  have eq : log 8 = log 2 + log 4 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [log_inv] at gt room
  rw [log_mul (by norm_num) hc.ne'] at room
  linarith [mul_lt_mul_of_pos_left gt pa]

theorem exponent (cpz : CPZ) :
    Tendsto (fun e : ℝ => log (worst e) / log e⁻¹) (𝓝[>] 0) (𝓝 (3/2)) :=
  transfer (incidence cpz) lower_exponent

#print axioms exponent
end
end ObjectiveTransport.Triple
