import Sequential.Horizon

/-!
# Irrevocable deadlines: selecting rows for all prefixes at once

One step asks a question, consumes its report and must output a decision
before seeing any more reports. At any prefix count the independent score
differences already due. The greedy construction picks a nonzero row at the
first unsatisfied deadline. That spends one unit of every positive residual.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

structure Due (V Q A : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  slot : Slot Q
  score : Scores V A

namespace Due

variable {V Q A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def quiet (ds : List (Due V Q A)) : Submodule ℝ V where
  carrier := {x | ∀ g ∈ ds, Rewards.tied g.score x}
  zero_mem' := fun _ _ _ _ => by simp
  add_mem' := by
    intro x y hx hy g hg i j
    rw [map_add,map_add,hx g hg i j,hy g hg i j]
  smul_mem' := by
    intro c x hx g hg i j
    rw [map_smul,map_smul,hx g hg i j]

variable {ds ps : List (Due V Q A)} {g : Due V Q A} {K : Submodule ℝ V}

theorem mem_quiet {x : V} : x ∈ quiet (g::ds) ↔ Rewards.tied g.score x ∧ x ∈ quiet ds := by
  change (∀ t ∈ g::ds, Rewards.tied t.score x) ↔ _
  exact List.forall_mem_cons

theorem one_cut (ds : List (Due V Q A)) (K : Submodule ℝ V) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ ps, ps <+: ds → K ≤ quiet ps ∨ (¬ K ≤ f.ker) ∧ quiet ps ≤ f.ker := by
  induction ds with
  | nil =>
    refine ⟨0,fun ps hp => .inl ?_⟩
    have h : ps = [] := by simpa using hp
    subst ps; exact fun _ _ _ hg => (List.not_mem_nil hg).elim
  | cons g ds ih =>
    by_cases h : ∀ x ∈ K, Rewards.tied g.score x
    · obtain ⟨f,hf⟩ := ih
      refine ⟨f,fun ps hp => ?_⟩
      cases ps with
      | nil => exact .inl fun _ _ _ hg => (List.not_mem_nil hg).elim
      | cons t ps =>
        obtain ⟨rfl,hpre⟩ := List.cons_prefix_cons.mp hp
        rcases hf ps hpre with hl|⟨h₁,h₂⟩
        · exact .inl fun x hx => mem_quiet.mpr ⟨h x hx,hl hx⟩
        · exact .inr ⟨h₁,fun _ hx => h₂ (mem_quiet.mp hx).2⟩
    · unfold Rewards.tied at h
      push Not at h
      obtain ⟨x,hx,i,j,he⟩ := h
      refine ⟨g.score i - g.score j,fun ps hp => ?_⟩
      cases ps with
      | nil => exact .inl fun _ _ _ hg => (List.not_mem_nil hg).elim
      | cons t ps =>
        obtain ⟨rfl,_⟩ := List.cons_prefix_cons.mp hp
        exact .inr ⟨fun hk => he (sub_eq_zero.mp (hk hx)),
          fun _ hy => sub_eq_zero.mpr ((mem_quiet.mp hy).1 i j)⟩

/-- Rank still missing if observations have common kernel K. -/
def work (K : Submodule ℝ V) (ds : List (Due V Q A)) :=
  finrank ℝ K - finrank ℝ (K ⊓ quiet ds : Submodule ℝ V)

def ready (K : Submodule ℝ V) (ds : List (Due V Q A)) :=
  ∀ ps, ps <+: ds → work K ps ≤ total (ps.map slot)

variable [FiniteDimensional ℝ V]

theorem work_zero : work K ps = 0 ↔ K ≤ quiet ps := by
  unfold work
  rw [Nat.sub_eq_zero_iff_le]
  constructor
  · exact fun h => inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left h)
  · exact fun h => (Submodule.finrank_mono (le_inf le_rfl h))

private theorem one_step {f : V →ₗ[ℝ] ℝ}
    (h : K ≤ quiet ps ∨ (¬ K ≤ f.ker) ∧ quiet ps ≤ f.ker) :
    work (K ⊓ f.ker) ps ≤ work K ps - 1 := by
  rcases h with h|⟨hne,hf⟩
  · rw [work_zero.mpr (inf_le_left.trans h)]; exact Nat.zero_le _
  have hd : finrank ℝ (K ⊓ f.ker : Submodule ℝ V) < finrank ℝ K := by
    by_contra! hn
    exact hne (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left hn))
  unfold work
  rw [inf_assoc,inf_eq_right.mpr hf]
  omega

/-- Fill a width-d report before advancing to the next step. -/
theorem slice (K : Submodule ℝ V) (ds : List (Due V Q A)) (d : ℕ) :
    ∃ B : V →ₗ[ℝ] Coord d, ∀ ps, ps <+: ds → work (K ⊓ B.ker) ps ≤ work K ps - d := by
  induction d generalizing K with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨f,hf⟩ := one_cut ds K
    obtain ⟨G,hG⟩ := ih (K ⊓ f.ker)
    let L : V →ₗ[ℝ] Coord 1 := LinearMap.pi fun _ => f
    have hk : (pack G L).ker = f.ker ⊓ G.ker := by
      ext x
      rw [LinearMap.mem_ker,pack_zero,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker]
      exact ⟨fun h => ⟨congrFun h.2 0,h.1⟩,fun h => ⟨h.2,funext fun _ => h.1⟩⟩
    refine ⟨pack G L,fun ps hp => ?_⟩
    rw [hk,← inf_assoc]
    have h := one_step (hf ps hp)
    exact (hG ps hp).trans (by omega)

/-- The first block meets its deadline and leaves every later prefix feasible. -/
theorem ready.first (h : ready K (g::ds)) :
    ∃ B : V →ₗ[ℝ] Coord g.slot.width,
      (∀ x ∈ K ⊓ B.ker, Rewards.tied g.score x) ∧ ready (K ⊓ B.ker) ds := by
  obtain ⟨B,hB⟩ := slice K (g::ds) g.slot.width
  have aux (ps) (hp : ps <+: ds) : work (K ⊓ B.ker) (g::ps) ≤ total (ps.map slot) := by
    have hpre : g::ps <+: g::ds := List.cons_prefix_cons.mpr ⟨rfl,hp⟩
    have hs := h (g::ps) hpre
    rw [List.map_cons,total_cons] at hs
    exact (hB _ hpre).trans (by omega)
  have hz : K ⊓ B.ker ≤ quiet [g] := work_zero.mp (Nat.eq_zero_of_le_zero
    (aux [] List.nil_prefix))
  have hi (x) (hx : x ∈ K ⊓ B.ker) := (mem_quiet.mp (hz hx)).1
  refine ⟨B,hi,fun ps hp => ?_⟩
  have he : K ⊓ B.ker ⊓ quiet (g::ps) = K ⊓ B.ker ⊓ quiet ps := by
    ext x
    exact ⟨fun h => ⟨h.1,(mem_quiet.mp h.2).2⟩,fun h => ⟨h.1,mem_quiet.mpr ⟨hi _ h.1,h.2⟩⟩⟩
  have h' := aux ps hp
  unfold work at *
  rwa [he] at h'

end Due
end Sequential
