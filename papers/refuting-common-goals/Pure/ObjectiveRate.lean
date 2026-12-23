import Pure.ObjectiveTelescope
import Pure.ObjectiveBranch

/-! Logarithmic scale calculus. An ultrafilter allows every fixed finite
request for partitions to be imposed eventually, without discretizing the
limiting domain. The high-low comparison scale may move with the sample. -/
namespace ObjectiveTransport.Triple.CPZProof
open Filter Real Topology
noncomputable section
variable {dim : ℕ}

theorem rad_pos (R x : ℝ) : 0 < rad R x := exp_pos _

theorem rad_add (R x y : ℝ) : rad R (x+y) = rad R x * rad R y := by
  unfold rad; rw [← exp_add]; congr 1; ring

theorem rad_mono {R x y : ℝ} (h : 0 < R) (l : x ≤ y) : rad R y ≤ rad R x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg l) h.le)

theorem rad_valid {R x y z : ℝ} (h : 0 < R) (l : z ≤ x+y) :
    Radius (rad R x) (rad R z) (rad R y) :=
  ⟨rad_pos ..,rad_pos ..,rad_pos ..,by rw [← rad_add]; exact rad_mono h l⟩

structure Sample (dim : ℕ) where
  R : ℝ
  H : ℝ
  S : Finset (Flag dim)
  pos : 0 < R
  ne : S.Nonempty
  unit : ∀ p ∈ S, p.unit
  one : 1 ≤ H

def Sample.m (i : Sample dim) (x y z : ℝ) := mass i.S (rad i.R x) (rad i.R z) (rad i.R y)
def Sample.rich (i : Sample dim) (x y z : ℝ) := Rich i.S i.H (rad i.R x) (rad i.R z) (rad i.R y)

abbrev Net (dim : ℕ) := Ultrafilter (Sample dim)
abbrev along (F : Net dim) := (F : Filter (Sample dim))

structure Rate (F : Net dim) (f : Sample dim → ℝ) (x : ℝ) : Prop where
  pos : ∀ᶠ i in along F, 0 < f i
  lim : Tendsto (fun i => log (f i)/i.R) (along F) (𝓝 x)

structure Large (F : Net dim) (d : ℝ) : Prop where
  grows : Tendsto Sample.R (along F) atTop
  loss : Rate F Sample.H 0
  size : Rate F (fun i => i.S.card) d
  rich : ∀ x y z, D x y z → ∀ᶠ i in along F, i.rich x y z

variable {F : Net dim} {f g : Sample dim → ℝ} {x y d : ℝ}

theorem cluster {α : Type} (U : Ultrafilter α) {a b : ℝ} {f : α → ℝ}
    (h : ∀ᶠ i in (U : Filter α), f i ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, Tendsto f (U : Filter α) (𝓝 x) := by
  obtain ⟨x,hx,l⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) (Ultrafilter.mem_map.mpr h)
  rw [Ultrafilter.coe_map] at l; exact ⟨x,hx,l⟩

theorem Rate.mul (hf : Rate F f x) (hg : Rate F g y) : Rate F (fun i => f i*g i) (x+y) := by
  constructor
  · filter_upwards [hf.pos,hg.pos] with i l r using mul_pos l r
  · apply (hf.lim.add hg.lim).congr'; filter_upwards [hf.pos,hg.pos] with i l r
    rw [log_mul l.ne' r.ne',add_div]

theorem Rate.div (hf : Rate F f x) (hg : Rate F g y) : Rate F (fun i => f i/g i) (x-y) := by
  constructor
  · filter_upwards [hf.pos,hg.pos] with i l r using div_pos l r
  · apply (hf.lim.sub hg.lim).congr'; filter_upwards [hf.pos,hg.pos] with i l r
    rw [log_div l.ne' r.ne',sub_div]

theorem Rate.pow (hf : Rate F f x) (n : ℕ) : Rate F (fun i => f i^n) (n*x) := by
  constructor
  · filter_upwards [hf.pos] with i l using pow_pos l n
  · apply (hf.lim.const_mul (n:ℝ)).congr'; filter_upwards with i; rw [log_pow,mul_div_assoc]

theorem Rate.le (hf : Rate F f x) (hg : Rate F g y) (h : ∀ᶠ i in along F, f i ≤ g i) : x ≤ y := by
  apply le_of_tendsto_of_tendsto hf.lim hg.lim
  filter_upwards [hf.pos,h] with i l m using div_le_div_of_nonneg_right (log_le_log l m) i.pos.le

theorem Rate.squeeze (hf : Rate F f x) (hg : Rate F g x) {h : Sample dim → ℝ}
    (l : ∀ᶠ i in along F, f i ≤ h i) (r : ∀ᶠ i in along F, h i ≤ g i) : Rate F h x := by
  have p : ∀ᶠ i in along F, 0 < h i := by filter_upwards [hf.pos,l] with i pi li using pi.trans_le li
  refine ⟨p,tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim ?_ ?_⟩
  · filter_upwards [hf.pos,l] with i pi li using div_le_div_of_nonneg_right (log_le_log pi li) i.pos.le
  · filter_upwards [p,r] with i pi li using div_le_div_of_nonneg_right (log_le_log pi li) i.pos.le

theorem Rate.congr (hf : Rate F f x) (h : ∀ᶠ i in along F, f i = g i) : Rate F g x :=
  hf.squeeze hf (h.mono (fun _ j => j.le)) (h.mono (fun _ j => j.ge))

theorem rate_rad (F : Net dim) (x : ℝ) : Rate F (fun i => rad i.R x) (-x) := by
  refine ⟨Eventually.of_forall (fun _ => rad_pos ..),tendsto_const_nhds.congr' ?_⟩
  filter_upwards with i; dsimp [rad]; rw [log_exp,mul_div_cancel_right₀ _ i.pos.ne']

theorem Large.const (h : Large F d) {c : ℝ} (p : 0 < c) : Rate F (fun _ => c) 0 :=
  ⟨Eventually.of_forall (fun _ => p),tendsto_const_nhds.div_atTop h.grows⟩

theorem Large.linear (h : Large F d) : Rate F Sample.R 0 :=
  ⟨Eventually.of_forall Sample.pos,isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.grows⟩

theorem Large.add (h : Large F d) (a : Rate F f 0) (b : Rate F g 0) : Rate F (fun i => f i+g i) 0 := by
  have t : Rate F (fun i => 2*max (f i) (g i)) 0 := by
    rw [← zero_add (0:ℝ)]
    apply (h.const (by norm_num : (0:ℝ)<2)).mul
    constructor
    · filter_upwards [a.pos] with i l using l.trans_le (le_max_left ..)
    · apply (show Tendsto _ _ (𝓝 (0:ℝ)) from (by simpa using a.lim.max b.lim :
        Tendsto (fun i => max (log (f i)/i.R) (log (g i)/i.R)) (along F) (𝓝 0))).congr'
      filter_upwards [a.pos,b.pos] with i l r
      rcases le_total (f i) (g i) with s|s
      · rw [max_eq_right s,max_eq_right (div_le_div_of_nonneg_right (log_le_log l s) i.pos.le)]
      · rw [max_eq_left s,max_eq_left (div_le_div_of_nonneg_right (log_le_log r s) i.pos.le)]
  apply a.squeeze t
  · filter_upwards [b.pos] with i l using le_add_of_nonneg_right l.le
  · filter_upwards with i; linarith [le_max_left (f i) (g i),le_max_right (f i) (g i)]

#print axioms Large.add
end
end ObjectiveTransport.Triple.CPZProof
