import Pure.ObjectiveRate

/-! The limit profile has exact submodularity, monotonicity, Lipschitz
control, and the full cardinality exponent on the terminal face. -/
namespace ObjectiveTransport.Triple.CPZProof
open Filter Real Topology Finset
noncomputable section
variable {dim : ℕ} [NeZero dim]
variable {F : Net dim} {d x y z X Y Z : ℝ} {f : Profile}

def Models (F : Net dim) (d : ℝ) (f : Profile) :=
  ∀ x y z, D x y z → Rate F (fun i => i.m x y z) (d - f x y z)

theorem Large.models (L : Large F d) : ∃ f : Profile, Models F d f := by
  have cell (x y z : ℝ) : ∃ r : ℝ, D x y z → Rate F (fun i => i.m x y z) r := by
    by_cases h : D x y z
    · have one (i : Sample dim) : 1 ≤ i.m x y z := mass_one i.ne (rad_valid i.pos h.2.2.2.2.2.2)
      have range : ∀ᶠ i in along F, log (i.m x y z)/i.R ∈ Set.Icc 0 (d+1) := by
        filter_upwards [L.size.lim.eventually (gt_mem_nhds (show d < d+1 by linarith))] with i l
        exact ⟨div_nonneg (log_nonneg (one i)) i.pos.le,
          (div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le (one i)) (mass_le_card ..)) i.pos.le).trans l.le⟩
      obtain ⟨r,_,t⟩ := cluster F range
      exact ⟨r, fun _ => ⟨Eventually.of_forall (fun i => zero_lt_one.trans_le (one i)),t⟩⟩
    · exact ⟨0,fun j => (h j).elim⟩
  choose r hr using cell
  refine ⟨fun x y z => d-r x y z,fun x y z h => ?_⟩
  rw [sub_sub_cancel]; exact hr x y z h

omit [NeZero dim] in
theorem Models.zero (m : Models F d f) (l : Large F d) : f 0 0 0 = 0 := by
  have eq (i : Sample dim) : i.m 0 0 0 = i.S.card := by
    refine le_antisymm (mass_le_card ..) ?_
    apply le_trans _ (count_le i.S _ _ _ ⟨0,0,0⟩)
    apply Nat.cast_le.mpr; apply card_le_card; intro p hp; apply mem_filter.mpr
    exact ⟨hp,by simpa [box,offset,pairing,rad,Flag.unit] using i.unit p hp⟩
  have t := (m 0 0 0 (by unfold D; norm_num)).congr (g := fun i => i.S.card) (Eventually.of_forall eq)
  linarith [tendsto_nhds_unique t.lim l.size.lim]

theorem Models.edge (m : Models F d f) (l : Large F d) (sep : ∀ᶠ i in along F, Sparse i.S (rad i.R 1) i.H) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y=1) : d ≤ face f x y := by
  have D0 : D x y (x+y) := by unfold D; split_ands <;> linarith
  have t : d-f x y (x+y) ≤ 0 := by
    have loss := l.loss.mul l.loss
    rw [add_zero] at loss
    apply (m _ _ _ D0).le loss
    filter_upwards [l.rich _ _ _ D0,sep] with i r iso
    obtain ⟨p,hp⟩ := i.ne
    apply le_trans (r p hp)
    have pos := zero_lt_one.trans_le i.one
    apply mul_le_mul_of_nonneg_left _ pos.le
    have prod : rad i.R x * rad i.R y = rad i.R 1 := by rw [← rad_add,h]
    have cap := iso (rad i.R x) (rad i.R y) (rad_pos ..) (rad_pos ..)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) i.pos.le))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) i.pos.le)) prod.ge p p hp
      (by simp [box,offset,pairing,(rad_pos ..).le,mul_nonneg])
    rw [prod,div_self (rad_pos ..).ne',one_pow,mul_one] at cap
    apply le_trans _ (le_of_sq_le_sq cap pos.le)
    apply Nat.cast_le.mpr; apply card_le_card
    intro q hq
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    have b := fine_box (rad_valid i.pos (le_refl (x+y))) eq.symm
    rw [h] at b
    have sm := rad_pos i.R 1
    exact mem_filter.mpr ⟨hq,box_mono (by linarith [rad_pos i.R x]) (by linarith)
      (by linarith [rad_pos i.R y]) b,by linarith [b.2.1]⟩
  unfold face; linarith

theorem Models.step (m : Models F d f) (l : Large F d) (h : D x y z) (j : D X Y Z)
    (a : x ≤ X) (b : y ≤ Y) (c : z ≤ Z) :
    0 ≤ f X Y Z - f x y z ∧ f X Y Z - f x y z ≤ dim*((X-x)+(Y-y))+(Z-z) := by
  have t := m _ _ _ h; have u := m _ _ _ j
  have e := u.le t (Eventually.of_forall (fun i => mass_mono i.S (rad_mono i.pos a)
    (rad_mono i.pos c) (rad_mono i.pos b)))
  have g := t.le (u.mul ((((l.const (by positivity : (0:ℝ)<(30^(2*dim+1)))).mul
    (((rate_rad F x).div (rate_rad F X)).pow dim)).mul ((rate_rad F z).div (rate_rad F Z))).mul
      (((rate_rad F y).div (rate_rad F Y)).pow dim))) (Eventually.of_forall (fun i =>
        mass_grow i.S (rad_valid i.pos j.2.2.2.2.2.2) (rad_valid i.pos h.2.2.2.2.2.2)
        (rad_mono i.pos a) (rad_mono i.pos c) (rad_mono i.pos b)))
  constructor <;> linarith

omit [NeZero dim] in
theorem rad_max (i : Sample dim) (x y : ℝ) : rad i.R (max x y) = min (rad i.R x) (rad i.R y) := by
  rcases le_total x y with a|a
  · rw [max_eq_right a,min_eq_right (rad_mono i.pos a)]
  · rw [max_eq_left a,min_eq_left (rad_mono i.pos a)]

omit [NeZero dim] in
theorem rad_min (i : Sample dim) (x y : ℝ) : rad i.R (min x y) = max (rad i.R x) (rad i.R y) := by
  rcases le_total x y with a|a
  · rw [min_eq_left a,max_eq_left (rad_mono i.pos a)]
  · rw [min_eq_right a,max_eq_right (rad_mono i.pos a)]

theorem dmax (h : D x y z) (j : D X Y Z) : D (max x X) (max y Y) (max z Z) := by
  obtain ⟨a,b,c,e,g,k,t⟩ := h; obtain ⟨A,B,C,E,G,K,T⟩ := j
  exact ⟨a.trans (le_max_left ..),max_le b B,c.trans (le_max_left ..),max_le e E,
    g.trans (le_max_left ..),max_le k K,max_le (t.trans (add_le_add (le_max_left ..) (le_max_left ..)))
      (T.trans (add_le_add (le_max_right ..) (le_max_right ..)))⟩

def balance (dim : ℕ) (f : Profile) : Profile := fun x y z => (f x y z + (dim-1:ℝ)*z)/dim

theorem Models.meet (m : Models F d f) (l : Large F d) {q : ℝ} (h : D x y z) (j : D X Y Z)
    (k : D (min x X) (min y Y) q) (height : q ≤ min z Z) :
    f (max x X) (max y Y) (max z Z) + f (min x X) (min y Y) q ≤ f x y z + f X Y Z := by
  have t := ((m _ _ _ h).mul (m _ _ _ j)).le (((l.loss.pow 2).mul (m _ _ _ (dmax h j))).mul
    (m _ _ _ k)) (by
      filter_upwards [l.loss.pos,l.rich _ _ _ h,l.rich _ _ _ j] with i pos a b
      have meet := rad_valid i.pos k.2.2.2.2.2.2
      have wide := rad_mono i.pos height
      simp only [Sample.m,rad_max,rad_min] at wide meet ⊢
      exact submass i.ne (rad_valid i.pos h.2.2.2.2.2.2) (rad_valid i.pos j.2.2.2.2.2.2) pos a b wide meet)
  linarith only [t]

theorem Models.branch (m : Models F d f) (l : Large F d) : Branch (balance dim f) := by
  have nat : 0 < dim := Nat.pos_of_ne_zero (NeZero.ne dim)
  have pos : 0 < (dim:ℝ) := by positivity
  have one : 1 ≤ (dim:ℝ) := by exact_mod_cast nat
  constructor
  · simp [balance,m.zero l]
  · intro x y z X Y Z h j a b c
    obtain ⟨lo,hi⟩ := m.step l h j a b c
    unfold balance; rw [← sub_div]
    exact ⟨div_nonneg (by linarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr c)]) pos.le,
      (div_le_iff₀ pos).mpr (by linarith)⟩
  intro x y z X Y Z h j k
  have t := m.meet l h j k le_rfl
  unfold balance; rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ pos.le
  linarith [congrArg (fun a : ℝ => (dim-1:ℝ)*a) (max_add_min z Z)]

#print axioms Large.models
#print axioms Models.edge
#print axioms Models.branch
end
end ObjectiveTransport.Triple.CPZProof
