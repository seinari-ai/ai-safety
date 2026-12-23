import Sequential.Prefix

/-!
# Causal output semantics and necessity of every prefix bound

A report at a step must decide the current task immediately. Future losses
may read that report; future reports cannot revise the decision. The
calibration test quantifies over every reached prefix.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {V Q A Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {ds : List (Due V Q A)}

inductive Online (S : Survey V Q Y) (A : Type) : List (Due V Q A) → Type
  | done : Online S A []
  | ask {g : Due V Q A} {gs : List (Due V Q A)} (t : Test S.law g.slot)
      (emit : t.domain → A) (next : t.domain → Online S A gs) : Online S A (g::gs)

namespace Online

/-- Every sufficiently good action prefix satisfies the indicated value test. -/
def good : {ds : List (Due V Q A)} → Online S A ds → Ball V → ℝ → ℝ → Prop
  | _, .done, _, _, _ => True
  | _, @ask _ _ _ _ _ _ _ _ g _ t emit next, x, δ, ε => ∀ u, t.near x δ u →
      (∀ b, g.score b x.val ≤ g.score (emit u) x.val + ε) ∧ (next u).good x δ ε

def attained : {ds : List (Due V Q A)} → Online S A ds → Ball V → Prop
  | _, .done, _ => True
  | _, .ask t _ next, x => (∃ u, t.near x 0 u) ∧ ∀ u, (next u).attained x

def attainedOnPath : {ds : List (Due V Q A)} → Online S A ds → Ball V → Prop
  | _, .done, _ => True
  | _, .ask t _ next, x => ∃ u, t.near x 0 u ∧ (next u).attainedOnPath x

theorem attained.onPath {p : Online S A ds} {x : Ball V} (h : p.attained x) :
    p.attainedOnPath x := by
  induction p with
  | done => trivial
  | ask t _ next ih =>
    obtain ⟨⟨u,hu⟩,hn⟩ := h
    exact ⟨u,hu,ih u (hn u)⟩

def uniform (p : Online S A ds) := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, p.good x δ ε

def calibrated (p : Online S A ds) := ∀ x, ∃ δ : ℝ, 0 < δ ∧ p.good x δ 0

theorem mono (p : Online S A ds) {x : Ball V} {δ ε : ℝ} (hd : 0 ≤ δ) (h : p.good x δ ε) :
    p.good x 0 ε := by
  induction p with
  | done => trivial
  | ask t _ next ih =>
    intro u hu
    have he := h u (fun v => (hu v).trans (by gcongr))
    exact ⟨he.1,ih u he.2⟩

def anti (x : Ball V) : Ball V := ⟨-x.val,by simpa using x.property⟩

/-- The same transcript gives approximate ties for all decisions in a prefix. -/
theorem path (ps rs : List (Due V Q A)) (p : Online S A (ps ++ rs)) {δ ε : ℝ}
    (hd : 0 < δ ∨ (δ = 0 ∧ p.attainedOnPath (origin V))) :
    ∃ F, Reads S (ps.map Due.slot) F ∧ ∀ x : Ball V, F x.val = 0 →
      p.good x δ ε → p.good (anti x) δ ε →
        ∀ g ∈ ps, ∀ i j, g.score i x.val ≤ g.score j x.val + 2*ε := by
  induction ps with
  | nil => exact ⟨_,.nil,by simp⟩
  | cons g gs ih =>
    cases p with
    | ask t emit next =>
      obtain ⟨B,hpos,hzero⟩ := t.section
      have step : ∃ u, (∀ x : Ball V, B (S.gain t.query x.val) = 0 → t.near x δ u) ∧
          (0 < δ ∨ (δ = 0 ∧ (next u).attainedOnPath (origin V))) := by
        rcases hd with h | ⟨rfl,u,hu,hn⟩
        · obtain ⟨u,hu⟩ := hpos δ h
          exact ⟨u,hu,.inl h⟩
        · exact ⟨u,hzero u hu,.inr ⟨rfl,hn⟩⟩
      obtain ⟨u,hu,hd'⟩ := step
      obtain ⟨G,hG,hg⟩ := ih (next u) hd'
      refine ⟨_,.step t.available B hG,fun x hx hp hn b hb i j => ?_⟩
      obtain ⟨hl,hr⟩ := (pack_zero _ _ _).mp hx
      have h₁ := hp u (hu x hl)
      have h₂ := hn u (hu _ (by simp only [anti,map_neg]; exact neg_eq_zero.mpr hl))
      rcases List.mem_cons.mp hb with rfl|hb'
      · have h := h₂.1 j
        simp only [anti,map_neg] at h
        linarith [h₁.1 i]
      · exact hg x hr h₁.2 h₂.2 b hb' i j

abbrev Index (ps : List (Due V Q A)) := Option (Fin ps.length × A)

def bundle (ps : List (Due V Q A)) (a : A) : Scores V (Index ps)
  | none => 0
  | some i => (ps.get i.1).score i.2 - (ps.get i.1).score a

variable [Fintype A]

omit [Fintype A] in
theorem prefix_rank [FiniteDimensional ℝ V] (ps : List (Due V Q A)) (a : A) :
    rank (bundle ps a) none = Due.work ⊤ ps := by
  let D := Rewards.diff (bundle ps a) none
  have hk : D.ker = Due.quiet ps := by
    ext x
    rw [LinearMap.mem_ker,Rewards.zero_iff]
    constructor
    · intro h g hg i j
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
      have he := h (some (k,i)) (some (k,j))
      exact sub_left_inj.mp he
    · intro h
      have he (i : Index ps) : bundle ps a i x = 0 := by
        cases i with
        | none => rfl
        | some k => exact sub_eq_zero.mpr (h _ (List.get_mem _ _) _ _)
      exact fun i j => (he i).trans (he j).symm
  have h := D.finrank_range_add_finrank_ker
  rw [hk] at h
  unfold Due.work
  rw [top_inf_eq,finrank_top,← h,Nat.add_sub_cancel]
  rfl

/-- Either uniform value calibration, or pointwise calibration with on-path
attainment at the origin, forces all the prefix inequalities. -/
theorem necessary [FiniteDimensional ℝ V] (a : A) (p : Online S A ds)
    (hp : p.uniform ∨ (p.attainedOnPath (origin V) ∧ p.calibrated)) : Due.ready ⊤ ds := by
  rintro ps ⟨rs,rfl⟩
  rw [← prefix_rank ps a]
  suffices h : Approaches S (ps.map Due.slot) (bundle ps a) from h.rank_le none
  intro ε he
  have budget : ∃ δ e, (0 < δ ∨ (δ = 0 ∧ p.attainedOnPath (origin V))) ∧ (∀ x, p.good x δ e) ∧
      4*e ≤ ε := by
    rcases hp with hp|⟨ht,hc⟩
    · obtain ⟨δ,hd,h⟩ := hp (ε/4) (by positivity)
      exact ⟨δ,ε/4,.inl hd,h,by linarith⟩
    · refine ⟨0,0,.inr ⟨rfl,ht⟩,fun x => ?_,by linarith⟩
      obtain ⟨δ,hd,hh⟩ := hc x
      exact p.mono hd.le hh
  obtain ⟨δ,e,hd,hm,hl⟩ := budget
  obtain ⟨F,hF,hx⟩ := path (ε := e) ps rs p hd
  refine ⟨F,hF,fun x hz i j => ?_⟩
  have hq := hx x hz (hm x) (hm _)
  have hb (i : Index ps) : |bundle ps a i x.val| ≤ ε/2 := by
    cases i with
    | none => simpa [bundle] using (half_pos he).le
    | some k =>
      have hv := hq _ (List.get_mem ps k.1)
      rw [bundle,LinearMap.sub_apply,abs_le]
      constructor <;> linarith [hv k.2 a,hv a k.2]
  linarith [(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1]

end Online
end Sequential
