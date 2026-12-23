import Pure.StateMachine

/-! The full controlled distinguishing horizon is attained with stationary
rational state emissions and a positive, uniformly mixing transition. -/
namespace Controlled.State
open Sharp Machine Modes
noncomputable section

variable {d e : ℕ}

def Exact (d e : ℕ) := ∃ P : Machine Bool Bool (S d), ∃ Q : Machine Bool Bool (S e),
  Nonempty (Mixing P) ∧ Nonempty (Mixing Q) ∧
  (∀ w : Word, w.length ≤ d+e → P.law w = Q.law w) ∧
  ∃ w : Word, w.length = d+e+1 ∧ P.law w ≠ Q.law w

private theorem ordered (hd : d ≤ e) (he : 0 < e) : Exact d e := by
  obtain ⟨a,b,same,ne⟩ := match_lags hd he
  obtain ⟨p,hp,A⟩ := a.small
  obtain ⟨q,hq,B⟩ := b.small
  let t := min p q
  have ht : 0 < t := lt_min hp hq
  have h : 0 < (t : ℝ) := by exact_mod_cast ht
  have g := A t ht (min_le_left _ _)
  have f := B t ht (min_le_right _ _)
  let r := a.marked ht g
  let s := b.marked ht f
  have l (k) (pos : 0 < k) (lt : k < d+e) : r.lag k = s.lag k := by
    simp only [r,s,lag_eq,same k pos lt]
  refine ⟨_,_,⟨a.mixing ht g⟩,⟨b.mixing ht f⟩,r.agree s l,r.witness s l h.ne' (by omega) ?_⟩
  simp only [r,s,lag_eq,ne_eq,add_right_inj,mul_right_inj' (pow_ne_zero _ h.ne')]
  exact_mod_cast ne

private theorem single : Exact 0 0 := by
  let a : Modes 0 := ⟨0,by omega,by simp,0,fun _ => 1,rfl,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨p,hp,A⟩ := a.small
  have h : 0 < p/2 := by positivity
  have g := A p hp le_rfl
  have f := A (p/2) h (by linarith)
  refine ⟨_,_,⟨a.mixing hp g⟩,⟨a.mixing h f⟩,fun w le => ?_,[(false,false)],rfl,?_⟩
  · have : w = [] := List.length_eq_zero_iff.mp (by omega); simp [this]
  · rw [(a.marked hp g).law,(a.marked h f).law,Marked.nil,Marked.nil,law_nil,law_nil]
    have pp : 0 < (p : ℝ) := by exact_mod_cast hp
    simp [sign]; linarith

theorem exact_sizes (d e : ℕ) : Exact d e := by
  by_cases eq : e = 0 ∧ d = 0
  · rw [eq.1,eq.2]; exact single
  by_cases h : d ≤ e
  · exact ordered h (by omega)
  obtain ⟨P,Q,p,q,same,w,hw,gap⟩ := ordered (show e ≤ d by omega) (by omega)
  exact ⟨Q,P,q,p,fun v l => (same v (by omega)).symm,w,by omega,Ne.symm gap⟩

/-- Prescribed sizes and one pair attaining the bound against all adaptive
experiments simultaneously, with stationary rational state-only emissions. -/
theorem optimal {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ (S U : Type) (_ : Fintype S) (_ : Fintype U),
      Fintype.card S = n ∧ Fintype.card U = m ∧
      ∃ (P : Machine Bool Bool S) (Q : Machine Bool Bool U),
        Nonempty (Mixing P) ∧ Nonempty (Mixing Q) ∧
        ∀ k, (∃ a : Experiment Bool Bool k, P.report a ≠ Q.report a) ↔ n+m-1 ≤ k := by
  obtain _|d := n
  · omega
  obtain _|e := m
  · omega
  obtain ⟨P,Q,p,q,same,w,hw,gap⟩ := exact_sizes d e
  refine ⟨S d,S e,inferInstance,inferInstance,by simp [S],by simp [S],P,Q,p,q,fun k => ?_⟩
  rw [adaptive_iff]
  constructor
  · rintro ⟨v,le,h⟩
    have := not_le.mp (fun a => h (same v a)); omega
  · intro h; exact ⟨w,by omega,gap⟩

#print axioms exact_sizes
#print axioms optimal
end
end Controlled.State
