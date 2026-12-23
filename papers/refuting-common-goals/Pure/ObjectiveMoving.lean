import Pure.ObjectiveProfile

namespace ObjectiveTransport.Triple.CPZProof
open Filter Real Topology
noncomputable section
theorem eventually_choose {ι α : Type} [Nonempty α] {F : Filter ι} {p : ι → α → Prop}
    (h : ∀ᶠ i in F, ∃ x, p i x) : ∃ f : ι → α, ∀ᶠ i in F, p i (f i) := by
  classical
  let f (i : ι) := if w : ∃ x, p i x then w.choose else Classical.arbitrary α
  refine ⟨f,?_⟩
  filter_upwards [h] with i e
  unfold f; rw [dif_pos e]; exact e.choose_spec

variable {dim : ℕ} [NeZero dim]
variable {F : Net dim} {d x y t s : ℝ} {f : Profile} {b : Sample dim → ℝ}

omit [NeZero dim] in
theorem Rate.factor (h : Rate F b (-s)) :
    ∃ Q : Sample dim → ℝ, Rate F Q 0 ∧ ∀ᶠ i in along F,
      1 ≤ Q i ∧ b i ≤ Q i*rad i.R s ∧ rad i.R s ≤ Q i*b i := by
  let Q (i : Sample dim) := exp |log (b i/rad i.R s)|
  refine ⟨Q,⟨Eventually.of_forall (fun _ => exp_pos _),?_⟩,?_⟩
  · have a := (h.div (rate_rad F s)).lim.abs; rw [sub_self,abs_zero] at a
    apply a.congr'; filter_upwards with i; rw [abs_div,abs_of_pos i.pos]; unfold Q; rw [log_exp]
  · filter_upwards [h.pos] with i pi
    have p := rad_pos i.R s
    refine ⟨one_le_exp (abs_nonneg _),?_,?_⟩
    · rw [← div_le_iff₀ p]; exact (log_le_iff_le_exp (by positivity)).mp (le_abs_self _)
    · rw [← div_le_iff₀ pi]; apply (log_le_iff_le_exp (by positivity)).mp
      rw [← inv_div,log_inv]; exact neg_le_abs _

omit [NeZero dim] in
theorem moving (l : Large F d) (h : Rate F b (-s)) {g : Sample dim → ℝ → ℝ} {r : ℝ}
    (a : Rate F (fun i => g i (rad i.R s)) r)
    (grow : ∀ i : Sample dim, ∀ B C Q : ℝ, 0 < C → 1 ≤ Q → B ≤ Q*C →
      g i B ≤ (30^(2*dim+1))*Q^(dim+1)*g i C) : Rate F (fun i => g i (b i)) r := by
  obtain ⟨Q,e,z⟩ := h.factor
  have k := (l.const (by positivity : (0:ℝ)<(30^(2*dim+1)))).mul (e.pow (dim+1))
  simp only [mul_zero,add_zero] at k
  have up := k.mul a; have low := a.div k; rw [zero_add] at up; rw [sub_zero] at low
  apply low.squeeze up
  · filter_upwards [z,h.pos,k.pos] with i hz p kp
    exact (div_le_iff₀ kp).mpr (by rw [mul_comm]; exact grow i _ _ _ p hz.1 hz.2.2)
  · filter_upwards [z] with i hz using grow i _ _ _ (rad_pos ..) hz.1 hz.2.1

omit [NeZero dim] in
theorem Rate.eventually_lt {g : Sample dim → ℝ} (hf : Rate F b x) (hg : Rate F g y) (h : x < y) :
    ∀ᶠ i in along F, b i < g i := by
  by_contra bad
  exact h.not_ge (hg.le hf ((Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp bad)).mono
    fun _ e => le_of_not_gt e))

omit [NeZero dim] in
theorem tested_rate {b : Sample dim → ℝ}
    (e : ∀ᶠ i in along F, rad i.R (1-x-y) ≤ b i ∧ b i ≤ 1) :
    ∃ s, 0 ≤ s ∧ s ≤ 1-x-y ∧ Rate F b (-s) := by
  have p := e.mono (fun i h => (rad_pos ..).trans_le h.1)
  have g : ∀ᶠ i in along F, log (b i)/i.R ∈ Set.Icc (-(1-x-y)) 0 := by
    filter_upwards [e,p] with i h hi
    have a := log_le_log (rad_pos ..) h.1
    unfold rad at a; rw [log_exp] at a
    exact ⟨(le_div_iff₀ i.pos).mpr a,div_nonpos_of_nonpos_of_nonneg (log_nonpos hi.le h.2) i.pos.le⟩
  obtain ⟨u,⟨a,c⟩,l⟩ := cluster F g
  exact ⟨-u,by linarith,by linarith,⟨p,by rw [neg_neg]; exact l⟩⟩

theorem Models.pair (m : Models F d f) (l : Large F d) (h : Rate F b (-s))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (small : x+y+s ≤ 1) :
    Rate F (fun i => MP i.S (rad i.R x) (rad i.R y) (b i)) (d-face f (x+s) y) ∧
    Rate F (fun i => ML i.S (rad i.R x) (rad i.R y) (b i)) (d-face f x (y+s)) := by
  constructor
  · apply moving l h
    · apply (m (x+s) y (x+s+y) (by unfold D; split_ands <;> linarith)).congr
      filter_upwards with i; simp only [Sample.m,MP,rad_add]; ring_nf
    · intro i B C Q pc pq le
      have j := grow_scale i.S (radius_p (rad_pos i.R x) (rad_pos i.R y) pc) pq pq le_rfl (by simp)
      simp only [one_pow,one_mul,mul_one] at j
      rw [pow_succ Q dim,← mul_assoc _ (Q^dim) Q]
      unfold MP; apply le_trans _ j; refine mass_mono _ ?_ ?_ le_rfl <;> rw [← mul_assoc Q C] <;> apply mul_le_mul_of_nonneg_right le <;> unfold rad <;> positivity
  · apply moving l h
    · apply (m x (y+s) (x+(y+s)) (by unfold D; split_ands <;> linarith)).congr
      filter_upwards with i; simp only [Sample.m,ML,rad_add]; ring_nf
    · intro i B C Q pc pq le
      have j := grow_scale i.S (radius_l (rad_pos i.R x) (rad_pos i.R y) pc) le_rfl pq pq (by simp)
      simp only [one_pow,one_mul,mul_one] at j
      rw [pow_succ' Q dim,← mul_assoc _ Q (Q^dim)]
      unfold ML; apply le_trans _ j; refine mass_mono _ le_rfl ?_ ?_ <;> rw [← mul_assoc Q C] <;> apply mul_le_mul_of_nonneg_right le <;> unfold rad <;> positivity

omit [NeZero dim] in
theorem Large.penalty (l : Large F d) {C : ℝ} (hc : 0 < C) (k : ℕ) (t : ℝ) :
    Rate F (fun i => penalty dim C k (rad i.R t)) 0 := by
  have a : Rate F (fun i => |log (rad i.R t)|) 0 ∨ t = 0 := by
    by_cases ht : t = 0
    · exact Or.inr ht
    · left; have e := (l.const (abs_pos.mpr ht)).mul l.linear; rw [add_zero] at e
      apply e.congr; filter_upwards with i; rw [rad,log_exp,abs_mul,abs_neg,abs_of_pos i.pos]
  have r1 := l.const (by norm_num : (0:ℝ)<1)
  rcases a with a|rfl
  · have b := l.add r1 (by simpa using a.div (l.const (log_pos (by norm_num : (1:ℝ)<2))) :
        Rate F (fun i => |log (rad i.R t)|/log 2) 0)
    have p := ((((l.const (by norm_num : (0:ℝ)<4)).mul (b.pow 2)).mul (l.const hc)).mul
      ((l.add r1 a).pow k)).mul (l.const (by positivity : (0:ℝ)<(30^(2*dim+1)*4*4^dim)^2))
    simp only [mul_zero,add_zero] at p
    exact l.add (l.const (by norm_num : (0:ℝ)<16)) p
  · simp only [rad,neg_zero,zero_mul,exp_zero]; exact l.const (penalty_pos dim hc k 1)

#print axioms Models.pair
#print axioms Large.penalty
end
end ObjectiveTransport.Triple.CPZProof
