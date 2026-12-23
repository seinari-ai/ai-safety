import Oversight.Mutual
import Oversight.Operational

/-!
# Exact criteria for bounded and linear oversight

Schedules, monitors, clue budgets and query counts may all change with T.
Neither criterion assumes the sequence is monotone or has a limit.
-/
noncomputable section
namespace Oversight

abbrev Feasibility := ℕ → ℕ → Prop

def Collapses (W : Feasibility) : Prop := ∃ C : ℝ, ∀ T k, W T k → (k:ℝ) ≤ C

def Scales (W : Feasibility) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∃ k, W T k ∧ c * T ≤ k

/-- At each horizon *either* the soundness margin or the information budget may
be the limiting constraint. This disjunction is inside the universal quantifier. -/
def MICollapse (δ : ℝ) (ε : ℕ → ℝ) (β : ℕ → Coin) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ T : ℕ, room δ (β T).val * T ≤ D ∨ room δ (β T).val ^ 2 ≤ D * ε T

def LinearPrice (δ : ℝ) (ε : ℕ → ℝ) (β : ℕ → Coin) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    (β T).val + g ≤ δ ∧ ε T * T ≤ D

variable {δ : ℝ} {W : Feasibility} {α β : ℕ → Coin} {ε : ℕ → ℝ}

private theorem quota_bdd {C : ℝ} {T : ℕ} {K : Rules} {a b : Coin}
    (hc : 0 ≤ C) (h : ∀ k, Works K a b.val T k δ → (k:ℝ) ≤ C) : (quota K a b.val T δ:ℝ) ≤ C := by
  rcases Nat.eq_zero_or_pos (quota K a b.val T δ) with hq|hq
  · simpa [hq] using hc
  exact h _ (quota_works hq)

theorem gap_room {b : Coin} {g : ℝ} (hg : 0 < g) (hd : δ < 1) (h : b.val + g ≤ δ) :
    g ≤ room δ b.val := by
  apply le_trans _ (le_max_right _ _)
  exact (le_div_iff₀ (by linarith : 0 < 1-b.val)).mpr (by linarith [mul_nonneg hg.le b.lo])

theorem room_gap {b : Coin} {g : ℝ} (hg : 0 < g) (hd : δ < 1) (h : g ≤ room δ b.val) :
    b.val + (1-δ)*g ≤ δ := by
  have h' := (tilt_budget hd b.hi hg).mpr h
  unfold tilt at h'
  have hb : b.val ≤ δ := by linarith [mul_nonneg (sub_nonneg.mpr b.hi) hg.le]
  linarith [mul_nonneg (sub_nonneg.mpr hb) hg.le]

theorem mi_collapse_iff (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, 0 ≤ ε T)
    (hw : ∀ T k, W T k ↔ Works (fun _ => miLaw (ε T)) (α T) (β T).val T k δ) :
    Collapses W ↔ MICollapse δ ε β := by
  constructor
  · rintro ⟨C,hC⟩
    let B := max 0 C
    have hb : 0 ≤ B := le_max_left _ _
    refine ⟨132*(B+1),by positivity,fun T => ?_⟩
    have h := quota_bdd (K:=fun _ => miLaw (ε T)) (a:=α T) (b:=β T) (δ:=δ) (T:=T) hb
      (fun k h => (hC _ _ ((hw _ _).mpr h)).trans (le_max_right 0 C))
    rcases (mi_sandwich hd0 hd (he T) (α T) (β T) T).2 with h'|h'
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [mul_le_mul_of_nonneg_left h (he T)])
  · rintro ⟨D,hD,hh⟩
    have hm : 0 < margin δ := by unfold margin; linarith
    refine ⟨max D (8*D / margin δ ^ 2),fun T k h => ?_⟩
    obtain ⟨x,hx,hs⟩ := (hw _ _).mp h
    obtain ⟨hk,hi⟩ := mi_necessary hd0 hd (he T) hx hs
    rcases (he T).eq_or_lt with h0|h0
    · rcases hh T with h'|h'
      · exact (hk.trans h').trans (le_max_left _ _)
      rw [← h0,mul_zero] at h'
      have hz := eq_zero_of_pow_eq_zero ((sq_nonneg _).antisymm' h')
      rw [hz,zero_mul] at hk
      exact (hk.trans hD.le).trans (le_max_left _ _)
    rcases hh T with h'|h'
    · exact (hk.trans h').trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (by positivity : 0 < margin δ ^ 2)).mpr
    apply le_of_mul_le_mul_left _ h0
    linarith

/-- The additive integer loss is absorbed once `c*T ≥ 1`. -/
theorem eventually_large {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ T : ℕ, N ≤ T → 1 ≤ c * T := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  exact ⟨N, fun T h => (div_le_iff₀' hc).mp (hN.le.trans (by exact_mod_cast h))⟩

theorem mi_linear_iff (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, 0 ≤ ε T)
    (hw : ∀ T k, W T k ↔ Works (fun _ => miLaw (ε T)) (α T) (β T).val T k δ) :
    Scales W ↔ LinearPrice δ ε β := by
  constructor
  · rintro ⟨c,hc,N,hN⟩
    have hm : 0 < margin δ := by unfold margin; linarith
    refine ⟨(1-δ)*c,mul_pos (sub_pos.mpr hd) hc,8/(c*margin δ^2),by positivity,N+1,fun T ht => ?_⟩
    have ht' : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨k,hk,hk'⟩ := hN T (by omega)
    obtain ⟨x,hx,hs⟩ := (hw _ _).mp hk
    obtain ⟨hu,hi⟩ := mi_necessary hd0 hd (he T) hx hs
    refine ⟨room_gap hc hd (le_of_mul_le_mul_right (hk'.trans hu) ht'),?_⟩
    apply (le_div_iff₀ (by positivity : 0 < c*margin δ^2)).mpr
    have hr := room_mem hd (β T).hi
    have hh := mul_le_mul_of_nonneg_left hk' (mul_nonneg (he T) (sq_nonneg (margin δ)))
    linarith [pow_le_one₀ (n:=2) hr.1 hr.2]
  · rintro ⟨g,hg,D,hD,N,hN⟩
    let c := min (g/64) (g^2/(264*D))
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨M,hM⟩ := eventually_large hc
    refine ⟨c,hc,max M N,fun T ht => ?_⟩
    obtain ⟨hb,he'⟩ := hN T (le_of_max_le_right ht)
    have hq := gap_room hg hd hb
    let m := quota (fun _ => miLaw (ε T)) (α T) (β T).val T δ
    have hm := hM T (le_of_max_le_left ht)
    have hl : c * T ≤ m := by
      by_contra! h
      rcases (mi_sandwich hd0 hd (he T) (α T) (β T) T).2 with h'|h'
      · have h₀ : 64*c ≤ g := by linarith [show c ≤ g/64 from min_le_left _ _]
        have h₁ := mul_le_mul_of_nonneg_right (h₀.trans hq) (Nat.cast_nonneg (α:=ℝ) T)
        change _ < 32*((m:ℝ)+1) at h'
        linarith
      · have h₀ := (le_div_iff₀ (by positivity : 0 < 264*D)).mp
          (show c ≤ g^2/(264*D) from min_le_right _ _)
        have h₁ := mul_le_mul_of_nonneg_left he' hc.le
        have h₂ := mul_le_mul_of_nonneg_left (show (m:ℝ)+1 ≤ 2*(c*T) by linarith) (he T)
        change _ < 132*ε T*((m:ℝ)+1) at h'
        linarith [(sq_le_sq₀ hg.le (hg.le.trans hq)).mpr hq]
    refine ⟨m,(hw T m).mpr (quota_works ?_),hl⟩
    exact Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans_le (hm.trans hl))

/-- Full two-sided phase diagram for any weak monitor, including one obtained
by a game, with history-by-history mutual-information prices. -/
theorem weak_oversight_dichotomy (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, 0 ≤ ε T)
    (hw : ∀ T k, W T k ↔ Works (fun _ => miLaw (ε T)) (α T) (β T).val T k δ) :
    (Collapses W ↔ MICollapse δ ε β) ∧ (Scales W ↔ LinearPrice δ ε β) :=
  ⟨mi_collapse_iff hd0 hd he hw,mi_linear_iff hd0 hd he hw⟩

theorem interactive_regimes (a : ℕ → Coin) (d : ℕ → Debate)
    (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, 0 ≤ ε T) :
    let W := fun T k => Interactive (fun _ => miLaw (ε T)) (a T) (d T) T k δ
    (Collapses W ↔ MICollapse δ ε (fun T => (d T).error)) ∧
    (Scales W ↔ LinearPrice δ ε (fun T => (d T).error)) :=
  weak_oversight_dichotomy (α:=a) hd0 hd he (fun _ _ => interactive_iff)

theorem design_regimes (a s : ℕ → Coin) (n : ℕ → ℕ)
    (hd0 : 0 ≤ δ) (hd : δ < 1) (he : ∀ T, 0 ≤ ε T) :
    let W := fun T k => Design (fun _ => miLaw (ε T)) (s T) (a T) (n T) T k δ
    let b := fun T => best (s T) (a T) (n T)
    (Collapses W ↔ MICollapse δ ε b) ∧ (Scales W ↔ LinearPrice δ ε b) :=
  weak_oversight_dichotomy (α:=a) hd0 hd he (fun _ _ => design_exact)

end Oversight
