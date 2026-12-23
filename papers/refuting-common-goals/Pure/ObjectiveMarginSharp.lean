import Pure.ObjectiveMargin

/-! For arbitrary correlations the constant 1/2 in the inverse-margin
bound is optimal. These compact sets of probability pairs need n+1 rows at
margin 1/(2(n+2)); each missing row admits its grid node as an exact fit. -/
namespace ObjectiveTransport.Margin
open Finset
noncomputable section
variable {n : ℕ}

def slope (n : ℕ) : ℝ := n / ((n:ℝ)+2)
def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)
def target (i : Fin (n+1)) := slope n * node i + radius n

def band (i : Fin (n+1)) := {z ∈ square | |z.1-z.2| ≤ slope n ∧
    radius n ≤ |pred z (node i) - target i|}

private theorem scale (n : ℕ) : 0 ≤ slope n ∧ 0 < radius n ∧ slope n + 2 * radius n = 1 := by
  unfold slope radius; exact ⟨by positivity,by positivity,by field_simp⟩

theorem admissible (i : Fin (n+1)) : target i ∈ Set.Ioo (0:ℝ) 1 ∧ band i ⊆ square ∧ IsCompact (band i) := by
  obtain ⟨hm,hr,e⟩ := scale n
  obtain ⟨a,b⟩ := node_mem i
  refine ⟨⟨by unfold target; positivity,?_⟩,fun _ hz => hz.1,?_⟩
  · unfold target; nlinarith
  · have continuous : Continuous (fun z : ℝ × ℝ => |pred z (node i)-target i|) := by unfold pred; fun_prop
    exact (isCompact_Icc.prod isCompact_Icc).inter_right ((isClosed_le
      (continuous_fst.sub continuous_snd).abs continuous_const).inter
      (isClosed_le continuous_const continuous))

/-- Grid-node separation r and slope cap m imply margin r−m/(2n). -/
theorem cells (hn : 0 < n) (S : Fin (n+1) → Set (ℝ × ℝ)) (Y : Fin (n+1) → ℝ) {r m : ℝ}
    (bounds : ∀ i, ∀ z ∈ S i, |z.1-z.2| ≤ m ∧ r ≤ |pred z (node i)-Y i|) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i, ∀ z ∈ S i, r - (1/(2*n))*m ≤ |pred z t-Y i| := by
  intro t ht
  obtain ⟨i,hi⟩ := nearest hn ht
  refine ⟨i,fun z hz => ?_⟩
  obtain ⟨s,g⟩ := bounds i z hz
  have l := lipschitz z (node i) t (Y i)
  rw [abs_sub_comm (node i)] at l
  linarith [l.trans (mul_le_mul hi s (abs_nonneg _) (by positivity))]

theorem margin (hn : 0 < n) : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i : Fin (n+1),
    ∀ z ∈ band i, 1/(2*((n:ℝ)+2)) ≤ |pred z t - target i| := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : 1/(2*((n:ℝ)+2)) = radius n - (1/(2*n))*slope n := by
    unfold slope radius; field_simp; ring
  rw [eq]; exact cells hn band target (fun _ _ hz => hz.2)

def line (c h s : ℝ) := (h + (1-c)*s, h-c*s)

theorem line_eval (c h s t : ℝ) : pred (line c h s) t = h + (t-c)*s := by
  unfold pred line; dsimp only; ring

theorem line_slope (c h s : ℝ) : (line c h s).1 - (line c h s).2 = s := by
  unfold line; dsimp only; ring

theorem other (hnat : 0 < n) (i j : Fin (n+1)) (ne : i ≠ j) : ∃ z ∈ band i, pred z (node j) = target i := by
  obtain ⟨hm,hr,eq⟩ := scale n
  have hn : 0 < (n:ℝ) := by exact_mod_cast hnat
  have sep := spaced hnat ne
  have pos := lt_of_lt_of_le (by positivity : 0 < 1/(n:ℝ)) sep
  let s := radius n / |node i - node j|
  have hs : 0 ≤ s := div_nonneg hr.le pos.le
  have bound : s ≤ slope n := by
    apply (div_le_iff₀ pos).mpr
    exact le_trans (le_of_eq (by unfold radius slope; field_simp : radius n = slope n * (1/(n:ℝ))))
      (mul_le_mul_of_nonneg_left sep hm)
  have gap : |(node i-node j)*s| = radius n := by
    rw [abs_mul,abs_of_nonneg hs]; exact mul_div_cancel₀ _ pos.ne'
  obtain ⟨lo,up⟩ := abs_le.mp gap.le
  obtain ⟨a,b⟩ := node_mem i
  obtain ⟨c,d⟩ := node_mem j
  refine ⟨line (node j) (target i) s,⟨?_,?_,?_⟩,by rw [line_eval]; ring⟩
  · simp only [square,Set.mem_prod,Set.mem_Icc,line,target]
    have low := mul_le_mul_of_nonneg_left bound a
    have high := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr b)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · rw [line_slope,abs_of_nonneg hs]; exact bound
  · rw [line_eval,add_sub_cancel_left,gap]

theorem proper (hnat : 0 < n) (I : Finset (Fin (n+1))) (sm : I.card < n+1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ I, ∃ z ∈ band i, pred z t = target i := by
  obtain ⟨j,_,miss⟩ := exists_mem_notMem_of_card_lt_card (s := I) (t := univ) (by simpa using sm)
  exact ⟨node j,node_mem j,fun i hi => other hnat i j (fun e => miss (e ▸ hi))⟩

theorem band_nonempty (i : Fin (n+1)) : (band i).Nonempty := by
  obtain ⟨hm,hr,e⟩ := scale n
  obtain ⟨a,b⟩ := node_mem i
  have valid : target i + radius n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold target; positivity,by unfold target; nlinarith⟩
  refine ⟨(target i + radius n,target i + radius n),⟨valid,valid⟩,by simpa using hm,?_⟩
  have e' (x : ℝ) : pred (x,x) (node i) = x := by unfold pred; dsimp only; ring
  rw [e',add_sub_cancel_left,abs_of_pos hr]

/-- The universal bound is within two rows for arbitrary compact correlations.
Here N+1 = floor(1/(2ε))−1. -/
theorem near_count {ε : ℝ} (positive : 0 < ε) (small : 6*ε ≤ 1) :
    let N := ⌊1/(2*ε)⌋₊ - 2
    (∀ i : Fin (N+1), target i ∈ Set.Ioo (0:ℝ) 1 ∧ (band i).Nonempty ∧ band i ⊆ square ∧ IsCompact (band i)) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i : Fin (N+1), ∀ z ∈ band i, ε ≤ |pred z t-target i|) ∧
    (∀ I : Finset (Fin (N+1)), I.card < N+1 →
      ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ I, ∃ z ∈ band i, pred z t = target i) := by
  intro N
  have pos : 0 < 2*ε := by positivity
  have num : 3 ≤ ⌊1/(2*ε)⌋₊ := Nat.le_floor ((le_div_iff₀ pos).mpr (by norm_num; linarith))
  have hn : 0 < N := by unfold N; omega
  have h : (N:ℝ)+2 ≤ 1/(2*ε) := by
    rw [show (N:ℝ)+2 = (⌊1/(2*ε)⌋₊ : ℝ) by exact_mod_cast (by unfold N; omega : N+2 = ⌊1/(2*ε)⌋₊)]
    exact Nat.floor_le (by positivity)
  have le : ε ≤ 1/(2*((N:ℝ)+2)) := (le_div_iff₀ (by positivity)).mpr (by linarith [(le_div_iff₀ pos).mp h])
  refine ⟨fun i => ⟨(admissible i).1,band_nonempty i,(admissible i).2⟩,fun t ht => ?_,proper hn⟩
  obtain ⟨i,hi⟩ := margin hn t ht; exact ⟨i,fun z hz => le.trans (hi z hz)⟩

#print axioms admissible
#print axioms margin
#print axioms proper
#print axioms near_count
end
end ObjectiveTransport.Margin
