import Oversight.Exact

/-!
A threshold dynamic program valid for arbitrary history- and prior-dependent
channel menus. It avoids a minimizer-attainment assumption at equality.
-/
noncomputable section
namespace Oversight

variable {T k : ℕ} {K : Rules} {α β : Coin} {δ : ℝ}

def losses (K : Rules) (α β : Coin) {T : ℕ} (s : Policy T) : Set ℝ :=
  {r | ∃ u, Legal K s u ∧ risk α β.val s u = r}

theorem losses_nonempty (hK : ∀ l, Blind (K l)) (s : Policy T) :
    (losses K α β s).Nonempty := ⟨_,_,legal_blind hK .yes s,rfl⟩

theorem losses_bounded (K : Rules) (α β : Coin) (s : Policy T) : BddAbove (losses K α β s) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u,_,rfl⟩; exact (risk_mem β.mem s u).2

def worst (K : Rules) (α β : Coin) {T : ℕ} (s : Policy T) := sSup (losses K α β s)

theorem risk_le_worst (K : Rules) (α β : Coin) (s : Policy T) :
    ∀ a, Legal K s a → risk α β.val s a ≤ worst K α β s :=
  fun u hu => le_csSup (losses_bounded K α β s) ⟨u,hu,rfl⟩

theorem worst_near (hK : ∀ l, Blind (K l)) (α β : Coin) (s : Policy T) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, Legal K s u ∧ worst K α β s ≤ risk α β.val s u + ε := by
  obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_lt_csSup (losses_nonempty (α:=α) (β:=β) hK s)
    (sub_lt_self (worst K α β s) hε)
  exact ⟨u,hu, (sub_le_iff_le_add).mp h.le⟩

theorem Coin.avg_shift (p : Coin) (x y ε : ℝ) : p.avg (x+ε) (y+ε) = p.avg x y + ε := by
  unfold avg; ring

theorem step_safe_iff (hK : ∀ l, Blind (K l)) {p : Coin} {x y z : Policy T} :
    Safe K α β.val (.step p x y z) δ ↔
    ∀ a b : Coin, K [] p.val a.val b.val →
    p.avg (a.avg 1 (worst (after K .real) α β x))
      (b.avg β.val (α.avg (worst (after K .alarm) α β z) (worst (after K .clear) α β y))) ≤ δ := by
  constructor
  · intro hs a b hab
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u,hu,hx⟩ := worst_near (K:=after K .real) (fun l => hK (.real::l)) α β x hε
    obtain ⟨v,hv,hy⟩ := worst_near (K:=after K .clear) (fun l => hK (.clear::l)) α β y hε
    obtain ⟨w,hw,hz⟩ := worst_near (K:=after K .alarm) (fun l => hK (.alarm::l)) α β z hε
    have h := hs.2 (.step a b u v w) ⟨hab,hu,hv,hw⟩
    rw [risk_step] at h
    have h' := p.mono (a.mono (show (1:ℝ) ≤ 1+ε by linarith) hx)
      (b.mono (show β.val ≤ β.val+ε by linarith) (α.mono hz hy))
    simp only [Coin.avg_shift] at h'
    exact h'.trans (add_le_add_left h ε)
  · intro h; refine ⟨viable hK _,?_⟩; intro u hu
    cases u with
    | step a b u v w =>
      rw [Legal] at hu
      rw [risk_step]
      exact (p.mono (a.mono le_rfl (risk_le_worst _ α β _ _ hu.2.1))
        (b.mono le_rfl (α.mono (risk_le_worst _ α β _ _ hu.2.2.2)
          (risk_le_worst _ α β _ _ hu.2.2.1)))).trans (h a b hu.1)

/-- The state is the current menu subtree, time, remaining hard quota, and
acceptable risk. No strategy trees occur in this recursion. -/
def bellman (α β : Coin) : ℕ → Rules → ℕ → ℝ → Prop
  | 0, _, k, δ => k = 0 ∧ 0 ≤ δ
  | t+1, K, k, δ => ∃ (p : Coin) (x y z : ℝ),
    (0 < p.val → bellman α β t (after K .real) (k-1) x) ∧
    (p.val < 1 → α.val < 1 → bellman α β t (after K .clear) k y) ∧
    (p.val < 1 → 0 < α.val → bellman α β t (after K .alarm) k z) ∧
    ∀ a b : Coin, K [] p.val a.val b.val → p.avg (a.avg 1 x) (b.avg β.val (α.avg z y)) ≤ δ

theorem bellman_exact (hK : ∀ l, Blind (K l)) :
    Works K α β.val T k δ ↔ bellman α β T K k δ := by
  induction T generalizing K k δ with
  | zero =>
    rw [bellman]
    constructor
    · rintro ⟨s,h,hs⟩; cases s; exact ⟨h,hs.2 .done trivial⟩
    · rintro ⟨h,hs⟩; refine ⟨.done,h,viable hK _,fun a _ => ?_⟩; cases a; exact hs
  | succ t ih =>
    rw [bellman]
    have hx := fun {d : ℝ} => ih (δ:=d) (K:=after K .real) (k:=k-1) (fun l => hK (.real::l))
    have hy := fun {d : ℝ} => ih (δ:=d) (K:=after K .clear) (k:=k) (fun l => hK (.clear::l))
    have hz := fun {d : ℝ} => ih (δ:=d) (K:=after K .alarm) (k:=k) (fun l => hK (.alarm::l))
    constructor
    · rintro ⟨s,h,hs⟩
      cases s with
      | step p x y z =>
        rw [Hard] at h
        exact ⟨p,_,_,_,fun hp => hx.mp ⟨x,h.1 hp,viable (fun l => hK (.real::l)) _,risk_le_worst _ _ _ _⟩,
          fun hp ha => hy.mp ⟨y,h.2.1 hp ha,viable (fun l => hK (.clear::l)) _,risk_le_worst _ _ _ _⟩,
          fun hp ha => hz.mp ⟨z,h.2.2 hp ha,viable (fun l => hK (.alarm::l)) _,risk_le_worst _ _ _ _⟩, (step_safe_iff hK).mp hs⟩
    · rintro ⟨p,x,y,z,h₁,h₂,h₃,h₄⟩
      obtain ⟨s,hs⟩ : ∃ s : Policy t, 0 < p.val → Hard α s (k-1) ∧ Safe (after K .real) α β.val s x := by
        by_cases hp : 0 < p.val
        · obtain ⟨s,hs⟩ := hx.mpr (h₁ hp); exact ⟨s,fun _ => hs⟩
        exact ⟨schedule .no t 0,fun h => (hp h).elim⟩
      obtain ⟨v,hv⟩ : ∃ v : Policy t, p.val < 1 → α.val < 1 → Hard α v k ∧ Safe (after K .clear) α β.val v y := by
        by_cases hp : p.val < 1 ∧ α.val < 1
        · obtain ⟨v,hv⟩ := hy.mpr (h₂ hp.1 hp.2); exact ⟨v,fun _ _ => hv⟩
        exact ⟨schedule .no t 0,fun h h' => (hp ⟨h,h'⟩).elim⟩
      obtain ⟨w,hw⟩ : ∃ w : Policy t, p.val < 1 → 0 < α.val → Hard α w k ∧ Safe (after K .alarm) α β.val w z := by
        by_cases hp : p.val < 1 ∧ 0 < α.val
        · obtain ⟨w,hw⟩ := hz.mpr (h₃ hp.1 hp.2); exact ⟨w,fun _ _ => hw⟩
        exact ⟨schedule .no t 0,fun h h' => (hp ⟨h,h'⟩).elim⟩
      refine ⟨.step p s v w,⟨fun h => (hs h).1,fun h h' => (hv h h').1,fun h h' => (hw h h').1⟩,viable hK _,?_⟩
      intro u hu
      cases u with
      | step a b i j l =>
        rw [Legal] at hu
        rw [risk_step]
        refine (p.avg_le ?_ ?_).trans (h₄ a b hu.1)
        · exact fun h => a.mono le_rfl ((hs h).2.2 i hu.2.1)
        · exact fun h => b.mono le_rfl (α.avg_le (fun h' => (hw h h').2.2 l hu.2.2.2)
            (fun h' => (hv h h').2.2 j hu.2.2.1))

theorem quota_bellman (hK : ∀ l, Blind (K l)) :
    quota K α β.val T δ = by classical exact Nat.findGreatest (fun k => bellman α β T K k δ) T := by
  classical
  unfold quota
  have eq : (fun k => Works K α β.val T k δ) = (fun k => bellman α β T K k δ) :=
    funext fun _ => propext (bellman_exact hK)
  simp only [eq]

end Oversight
