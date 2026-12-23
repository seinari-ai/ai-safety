import Debate.Star

/-!
# Countergames: moving the blind spot and choosing a perfect test
-/
noncomputable section
namespace Debate
open Arena Block

namespace Spot
variable {d : ℕ} {H : Type} [Nonempty H] (good : H → Word d → Bool)

/-- The obfuscator can pick a fresh configuration *after* the question is
announced. A single compatible bad configuration now suffices. -/
def reactive : Dispute Bool (Word d) := by
  classical
  exact ⟨id,fun w u => if ∀ i, good i u = true then some w else none⟩

/-- Every allowed answer has an actual row witness at this history. -/
theorem reactive_law (p : Coin) (u : Word d) (s w : Bool) (r : ℝ) :
    r ∈ ((reactive good).law p u s w).allows ↔
    ∃ h, r ∈ ((task good).law p u s (w,h)).allows := by
  classical
  by_cases hf : ∀ i, good i u = true
  · simp [reactive,Dispute.law,Dispute.oriented,task,hf]
  · obtain ⟨i,hi⟩ := not_forall.mp hf
    constructor
    · intro h; exact ⟨i,by simpa [reactive,Dispute.law,Dispute.oriented,task,hf,hi] using h⟩
    · rintro ⟨j,hj⟩
      have ht := ((task good).law p u s (w,j)).bounds hj
      simpa [reactive,Dispute.law,Dispute.oriented,hf,observed,Band.free,Band.allows] using ht

/-- A single moving blind spot suffices against arbitrary interaction.
In contrast the same matrix with the row fixed admits amplification. -/
theorem moving_spot (hd : 2 ≤ d) (p : Coin) (hp : 1/2 < p.val) (n m : ℕ) (δ : ℝ) :
    Amplifies (fun _ => ((task (oneBlind (d := d))).silent p).game) Prod.fst ∧
    ((reactive (oneBlind (d := d))).Feasible p n m δ ↔ 1/2 ≤ δ) := by
  refine ⟨(Dispute.silent_iff _ (x := (true,default)) (y := (false,default)) rfl rfl _).mpr
    ⟨hp,oneBlind_sep hd⟩,?_,Dispute.chance _ _ _ _⟩
  intro h; by_contra! he
  obtain ⟨u,hu⟩ := (h.separated (x := true) (y := false) he rfl rfl).2
  have hb : ¬∀ i, oneBlind i u = true := fun hh => by simpa [oneBlind] using hh u
  simp [reactive,hb,Probe.differs] at hu

end Spot

namespace Parity
abbrev W := Bool × Bool

def truth (w : W) := w.1 != w.2

def menu (p : Coin) : Menu W :=
  .offer (.ask ⟨fun w => some w.1,p⟩) (.ask ⟨fun w => some w.2,p⟩)

lemma edge (p : Coin) {x y : W} (hx : truth x = true) (hy : truth y = false) :
    (menu p).edge x y = max 0 (p.val - 1/2) := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [truth,menu,Menu.edge,Probe.edge,Probe.differs] at hx hy ⊢

/-- Each opposite pair has a perfect separating action. -/
theorem pairwise {x y : W} (hx : truth x = true) (hy : truth y = false) :
    (menu one).game.fog x y = 0 := by
  have h := (menu one).price x y
  rw [edge _ hx hy] at h
  norm_num [one] at h; exact h

/-- One inspection is worthless for parity. The two coordinates have
identical marginal laws under equal mixtures on the two classes. The
verifier is free to randomize which coordinate it reads. -/
theorem one_shot (p : Coin) (δ : ℝ) :
    ((menu p).game.thenPlay (Arena.decide truth)).Meets (fun _ => δ) ↔ 1/2 ≤ δ := by
  rw [meets_iff]
  constructor
  · rintro ⟨s,hs⟩
    have ha : 2 ≤ risk s (true,false) + risk s (false,true) + risk s (true,true) + risk s (false,false) := by
      cases s with | mix q u v =>
      have a : 2 ≤ risk u (true,false) + risk u (false,true) + risk u (true,true) + risk u (false,false) := by
        let T : Block W := query (fun w => Band.biased p w.1)
        have he (b : Bool) : T.fog (b,!b) (b,b) = 1 := Probe.self _
        have h₁ := T.collision (he true) (g := Arena.decide truth) (c := 1)
          (fun s => (verdict_sum (x := (true,false)) (y := (true,true)) rfl rfl s).ge) u
        have h₂ := T.collision (he false) (g := Arena.decide truth) (c := 1)
          (fun s => (verdict_sum (x := (false,true)) (y := (false,false)) rfl rfl s).ge) u
        simp only [Bool.not_true,Bool.not_false] at h₁ h₂; linarith!
      have b : 2 ≤ risk v (true,false) + risk v (false,true) + risk v (true,true) + risk v (false,false) := by
        let T : Block W := query (fun w => Band.biased p w.2)
        have he (b : Bool) : T.fog (!b,b) (b,b) = 1 := Probe.self _
        have h₁ := T.collision (he true) (g := Arena.decide truth) (c := 1)
          (fun s => (verdict_sum (x := (false,true)) (y := (true,true)) rfl rfl s).ge) v
        have h₂ := T.collision (he false) (g := Arena.decide truth) (c := 1)
          (fun s => (verdict_sum (x := (true,false)) (y := (false,false)) rfl rfl s).ge) v
        simp only [Bool.not_true,Bool.not_false] at h₁ h₂; linarith!
      have e := avg_mono q.2 a b; rw [avg_same] at e
      erw [risk,risk,risk,risk]; exact e.trans_eq (by unfold avg; ring)
    change ∀ w, risk s w ≤ δ at hs
    linarith [hs (true,false),hs (false,true),hs (true,true),hs (false,false)]
  · intro h
    let s : Plan (Arena.decide truth) := .mix half .done .done
    obtain ⟨t,ht⟩ := (menu p).game.ignore s
    refine ⟨t,fun w => ?_⟩; rw [ht]
    change avg half (if truth w then zero else one : Coin) (if truth w then one else zero : Coin) ≤ δ
    cases truth w <;> norm_num [half,zero,one,avg] <;> linarith

theorem reusable (p : Coin) (hp : 1/2 < p.val) :
    Amplifies (fun _ => (menu p).game) truth := by
  rw [stationary_iff]; intro x y hx hy
  rw [Menu.fog_lt,edge _ hx hy]; exact lt_max_of_lt_right (sub_pos.mpr hp)

/-- With a single perfect menu occurrence there is no later opportunity to
repair the wrong choice, even though every pair has zero affinity. -/
def once (i : ℕ) : Block W := if i = 0 then (menu one).game else .exit

theorem finite_opportunity : ¬ Amplifies once truth := by
  intro h
  obtain ⟨n,hn⟩ := h (1/4) (by norm_num)
  have htail (k i : ℕ) : series once (i+1) k = .exit := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [series,ih]; simp [once,link]
  cases n with
  | zero =>
    obtain ⟨s,hs⟩ := (meets_iff _ _).mp hn
    have he := verdict_sum (truth := truth) (x := (true,false)) (y := (false,false)) rfl rfl s
    change ∀ w, risk s w ≤ (1:ℝ)/4 at hs
    linarith! [hs (true,false),hs (false,false)]
  | succ n =>
    rw [series,htail,play_link] at hn
    exact (by norm_num : ¬ (1:ℝ)/2 ≤ 1/4) ((one_shot one _).mp hn)

end Parity
end Debate
