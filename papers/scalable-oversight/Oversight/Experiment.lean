import Oversight.Regime

/-!
# One finite price for arbitrary prior-independent experiments

The menu need not be closed, or even convex. Independent thinning is enough.
At time T price a test by its hit probability divided by `1 + T * falseHit`.
-/
noncomputable section
namespace Oversight

structure Experiment (L : Law) : Prop where
  blind : Blind L
  stable : ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
    L p a b → ∀ c ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, L t (c*a) (c*b)

variable {L : Law} {T : ℕ} {δ : ℝ}

def frontier (L : Law) (T : ℕ) := {x : ℝ | ∃ p a b : Coin, p.val ∈ Set.Ioo (0:ℝ) 1 ∧
    L p.val a.val b.val ∧ x = a.val / (1 + T * b.val)}

def price (L : Law) (T : ℕ) := sSup (frontier L T)

theorem frontier_bound (L : Law) (T : ℕ) : BddAbove (frontier L T) := by
  refine ⟨1,?_⟩
  rintro x ⟨p,a,b,_,_,rfl⟩
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) b.lo
  exact (div_le_one (by linarith)).mpr (by linarith [a.hi])

theorem blind_frontier (h : Blind L) (T : ℕ) : 1 / (1 + (T:ℝ)) ∈ frontier L T := by
  let p : Coin := ⟨1/2,by norm_num, by norm_num⟩
  exact ⟨p,.yes,.yes,by norm_num [p],h _ p.mem _ Coin.yes.mem,by simp⟩

theorem blind_price (h : Blind L) (T : ℕ) : 1 / (1 + (T:ℝ)) ≤ price L T :=
  le_csSup (frontier_bound _ _) (blind_frontier h T)

theorem price_pos (h : Blind L) (T : ℕ) : 0 < price L T :=
  lt_of_lt_of_le (by positivity) (blind_price h T)

theorem price_upper (h : Blind L) (ht : 0 < T) : Upper L T (2*price L T) := by
  have hp := price_pos h T
  constructor
  · have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
    have hb := (div_le_iff₀ (by positivity : 0 < 1+(T:ℝ))).mp (blind_price h T)
    linarith [mul_le_mul_of_nonneg_left hT hp.le]
  intro p p' a a' b b' hL
  have hh : a / (1+T*b) ∈ frontier L T :=
    ⟨⟨p,p'.1.le,p'.2.le⟩,⟨a,a'.1,a'.2⟩,⟨b,b'.1,b'.2⟩,p',hL,rfl⟩
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) b'.1
  exact (div_le_iff₀ (by linarith : 0 < 1+T*b)).mp
    ((le_csSup (frontier_bound _ _) hh).trans (show price L T ≤ 2*price L T by linarith))

theorem price_lower (h : Experiment L) (T : ℕ) : Lower L T (price L T / 2) := by
  have hp := price_pos h.blind T
  obtain ⟨_,⟨p,a,b,hp',hL,rfl⟩,ha⟩ := exists_lt_of_lt_csSup
    (show (frontier L T).Nonempty from ⟨_,blind_frontier h.blind T⟩)
    (show price L T / 2 < price L T by linarith)
  intro c hc
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) b.lo
  let f := c / (1+T*b.val)
  have hf : f ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hc.1.le (by linarith),
    (div_le_one (by linarith)).mpr (by linarith [hc.2])⟩
  refine ⟨f*a.val,⟨mul_nonneg hf.1 a.lo,mul_le_one₀ hf.2 a.lo a.hi⟩,
    f*b.val,⟨mul_nonneg hf.1 b.lo,mul_le_one₀ hf.2 b.lo b.hi⟩,?_,?_,
    h.stable _ hp' _ a.mem _ b.mem hL f hf⟩
  · exact (mul_le_mul_of_nonneg_left ha.le hc.1.le).trans_eq (by unfold f; ring)
  · have he : f * (1+T*b.val) = c := div_mul_cancel₀ _ (by linarith)
    linarith [hf.1]

/-- Finite price theorem, uniform over the experiment and the error profile. -/
theorem experiment_quota (h : Experiment L) (ht : 0 < T) (hd0 : 0 ≤ δ) (hd : δ < 1)
    (α β : Coin) :
    let m := quota (fun _ => L) α β.val T δ
    margin δ ^ 2 * price L T * m ≤ 2 * room δ β.val ∧
    room δ β.val < 4 * price L T * ((m:ℝ)+1) := by
  intro m
  have hp := price_pos h.blind T
  obtain ⟨hx,hy⟩ := roc_sandwich h.blind (by positivity) (price_upper h.blind ht)
    (price_lower h T) hd0 hd α β
  constructor <;> unfold m <;> linarith

variable {W : Feasibility} {ℒ : ℕ → Law} {α β : ℕ → Coin}

def PriceCollapse (δ : ℝ) (ℒ : ℕ → Law) (β : ℕ → Coin) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, 0 < T → room δ (β T).val ≤ D * price (ℒ T) T

theorem experiment_collapse_iff (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, Experiment (ℒ T))
    (hw : ∀ T k, W T k ↔ Works (fun _ => ℒ T) (α T) (β T).val T k δ) :
    Collapses W ↔ PriceCollapse δ ℒ β := by
  constructor
  · rintro ⟨C,hC⟩
    have h0 : 0 ≤ max 0 C := le_max_left _ _
    refine ⟨4*(max 0 C+1),by positivity,fun T ht => ?_⟩
    let m := quota (fun _ => ℒ T) (α T) (β T).val T δ
    have hm : (m:ℝ) ≤ max 0 C := by
      rcases Nat.eq_zero_or_pos m with hz|hp
      · simp [hz]
      exact (hC _ _ ((hw T m).mpr (quota_works hp))).trans (le_max_right _ _)
    have hu := (experiment_quota (he T) ht hd0 hd (α T) (β T)).2
    have hh := mul_le_mul_of_nonneg_left hm (price_pos (he T).blind T).le
    unfold m at hh
    linarith
  · rintro ⟨D,hD,hh⟩
    have hp : 0 < margin δ := by unfold margin; linarith
    refine ⟨2*D/margin δ ^ 2, fun T k h => ?_⟩
    obtain ⟨x,hx,hs⟩ := (hw T k).mp h
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp only [Nat.cast_zero]; positivity
    have ht := hk.trans_le (hard_le hx)
    have hr := (necessary (he T).blind (price_lower (he T) T) hd0 hd hx hs).trans (hh T ht)
    apply (le_div_iff₀ (by positivity : 0 < margin δ ^ 2)).mpr
    apply le_of_mul_le_mul_left _ (price_pos (he T).blind T)
    linarith

theorem experiment_linear_iff (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, Experiment (ℒ T))
    (hw : ∀ T k, W T k ↔ Works (fun _ => ℒ T) (α T) (β T).val T k δ) :
    Scales W ↔ LinearPrice δ (fun T => price (ℒ T) T) β := by
  have hm : 0 < margin δ := by unfold margin; linarith
  constructor
  · rintro ⟨c,hc,N,hN⟩
    refine ⟨(1-δ)*c,mul_pos (sub_pos.mpr hd) hc,2/(c*margin δ^2),by positivity,N+1,fun T ht => ?_⟩
    have ht' : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨k,hk,hk'⟩ := hN T (by omega)
    obtain ⟨x,hx,hs⟩ := (hw _ _).mp hk
    have hb : ∀ _ : History, Blind (ℒ T) := fun _ => (he T).blind
    obtain ⟨u,hu,hl⟩ := schedule_converse (K:=fun _ => ℒ T) (ρ:=.no) hb
      (fun l p hp => hb l p hp 0 Coin.no.mem) hx
    rw [mass_no,mass_no] at hl
    have hh := (tilt_le_finish (α:=α T) (β T).hi (by omega) x u).trans (hs.2 _ (legal_finish hb hu))
    have hz := tilt_mono (β T).hi (le_of_mul_le_mul_right (hk'.trans hl) ht')
    refine ⟨room_gap hc hd ((tilt_budget hd (β T).hi hc).mp (hz.trans hh)),?_⟩
    have hr := necessary (he T).blind (price_lower (he T) T) hd0 hd hx hs
    apply (le_div_iff₀ (by positivity : 0 < c*margin δ^2)).mpr
    have hp := price_pos (he T).blind T
    have hi := mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ margin δ^2*price (ℒ T) T)
    linarith [(room_mem hd (β T).hi).2]
  · rintro ⟨g,hg,D,hD,N,hN⟩
    let c := g/(8*D)
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨M,hM⟩ := eventually_large hc
    refine ⟨c,hc,max M N + 1,fun T ht => ?_⟩
    obtain ⟨hb,he'⟩ := hN T (by omega)
    have hh := hM T (by omega)
    let m := quota (fun _ => ℒ T) (α T) (β T).val T δ
    have hl : c*T ≤ m := by
      by_contra! h
      have hh' := mul_le_mul_of_nonneg_left (show (m:ℝ)+1 ≤ 2*(c*T) by linarith)
        (price_pos (he T).blind T).le
      have hu := (experiment_quota (he T) (by omega : 0 < T) hd0 hd (α T) (β T)).2
      have hc' : c * (8 * D) = g := div_mul_cancel₀ _ (by positivity)
      unfold m at hh'
      linarith [mul_le_mul_of_nonneg_left he' hc.le,gap_room hg hd hb]
    have hp : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans_le (hh.trans hl))
    exact ⟨m,(hw _ _).mpr (quota_works hp),hl⟩

theorem experiment_design (a s : ℕ → Coin) (n : ℕ → ℕ) (hd0 : 0 ≤ δ) (hd : δ < 1)
    (he : ∀ T, Experiment (ℒ T)) :
    let W := fun T k => Design (fun _ => ℒ T) (s T) (a T) (n T) T k δ
    let b := fun T => best (s T) (a T) (n T)
    (Collapses W ↔ PriceCollapse δ ℒ b) ∧
    (Scales W ↔ LinearPrice δ (fun T => price (ℒ T) T) b) :=
  ⟨experiment_collapse_iff (α:=a) hd0 hd he (fun _ _ => design_exact),
   experiment_linear_iff (α:=a) hd0 hd he (fun _ _ => design_exact)⟩

end Oversight
