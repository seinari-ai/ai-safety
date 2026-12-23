import Pure.UniversalPrior.RawEffective
import Pure.UniversalPrior.RawLocal
import Pure.UniversalPrior.RawLive
import Pure.UniversalPrior.RawEnd

/-! Every computable atomless source admits a random history with recurring
raw undershoot, for every prescribed gap below one half. A single lower
semicomputable family pays for all thresholds and all graph branches. -/
namespace UniversalPrior
open Atomless

theorem raw_atomless_small {μ M : Word → ℝ} (hμ : Source μ) (ha : Atomless μ)
    (hu : Universal M) {t : ℝ} (ht : 0 < t) :
    ∃ α, MuRandom μ α ∧ ∀ N, ∃ n ≥ N, raw M α n < t ∧ 1/2-t < raw μ α n := by
  obtain ⟨P,hp,pu,pg⟩ := plans hμ ha
  obtain ⟨D,hD,du,dg⟩ := ratios hμ
  obtain ⟨hh,hy⟩ := contests hμ (universal_iff.mp hu).2.1
  obtain ⟨L,R,hl,hr,rules⟩ := race hh hy
  have h : Rules μ M P D L R := ⟨hμ,hu,pu,pg,du,dg,rules⟩
  obtain ⟨hb,budget⟩ := local_budget h
  let A := reachSup (Edge P D L R) rootNode (Mark μ P)
  let V := fun i => Demand.fund (A i)
  have hv : Lower (fun z : ℕ × Word => V z.1 z.2) := Demand.lower
    (lower_reachSup (re_edge hp hD hl hr) prim_root (lower_mark hμ hp) hb) budget
  have semi (i) : Semimeasure (V i) := ⟨(budget i).nn,(budget i).le [],(budget i).step⟩
  refine raw_of_graph_small hμ hu hp pu pg V hv semi (Stable μ M P D L R)
    (first h) (advance h ?_) ht
  intro i v hu y
  exact ((reachSup_lub hb i y).1 (.inr ⟨v,hu,rfl⟩)).trans ((budget i).meet y)

theorem raw_atomless {μ M : Word → ℝ} (hμ : Source μ) (ha : Atomless μ)
    (hu : Universal M) {δ : ℝ} (hd : δ < 1/2) :
    ∃ α, MuRandom μ α ∧ ∀ N, ∃ n ≥ N, raw M α n + δ < raw μ α n := by
  obtain ⟨α,hr,h⟩ := raw_atomless_small hμ ha hu (show (0:ℝ) < (1/2-δ)/2 by linarith)
  refine ⟨α,hr,fun N => ?_⟩
  obtain ⟨n,hn,h₁,h₂⟩ := h N
  exact ⟨n,hn,by linarith only [h₁,h₂]⟩

#print axioms raw_atomless_small
#print axioms raw_atomless
end UniversalPrior
