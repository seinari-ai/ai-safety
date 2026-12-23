import ELK.Bridge

namespace ELK.Design
variable {X K V I C : Type} (d : Design X K V I C)

/-- Closing a list of views under arbitrary decoding of the entire activation
vector subsumes the original list. The output wire realizes every training label. -/
def full : Design X Unit (Fin d.model.size → Bool) I C where
  model := d.model
  train := d.train
  sites := [()]
  view _ := id
  probes := d.probes
  setting := d.setting
  channel := d.channel
  faults := d.faults

theorem subsumes {w t} (h : d.Possible w t) : d.full.Possible w t := by
  obtain ⟨k,_,b,hb,ha,hc,⟨f,hf⟩,hr⟩ := h
  exact ⟨(),List.mem_cons_self,b,hb,ha,hc,⟨f ∘ d.view k,hf⟩,hr⟩

/-- Reachability in the activation/channel graph, contracting every two-step
walk via a common channel. Each endpoint must survive BOTH fault patterns. -/
inductive Anchored (b e : I → Bool) : (Fin d.model.size → Bool) → Prop where
  | train (x) (hx : x ∈ d.train) : Anchored b e (d.model.graph.run x)
  | step (i j) (hi : i ∈ d.probes) (hj : j ∈ d.probes)
      (bi : b i = false) (ei : e i = false) (bj : b j = false) (ej : e j = false)
      (ch : d.channel i = d.channel j) (prev : Anchored b e (d.model.graph.run (d.setting i))) :
      Anchored b e (d.model.graph.run (d.setting j))

theorem collapse (x : X) : d.full.Elicits x ↔
    ∀ b ∈ d.faults, ∀ e ∈ d.faults, d.Anchored b e (d.model.graph.run x) := by
  classical
  rw [elicitation_iff, certified_iff]
  constructor
  · intro hn b hb e he
    apply Classical.byContradiction; intro hx
    let f (v : Fin d.model.size → Bool) := v d.model.output
    let g v := if d.Anchored b e v then f v else !f v
    let bias (c : C) := decide (¬∃ i ∈ d.probes, b i = false ∧ e i = false ∧ d.channel i = c ∧
      d.Anchored b e (d.model.graph.run (d.setting i)))
    let a : Vertex (Fin d.model.size → Bool) C → Bool := Sum.elim f (Sum.elim g bias)
    have sat : Sat (d.full.fork () () b e x) a := by
      apply (d.full.sat_fork ..).mpr
      refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro y hy
        change g (d.model.graph.run y) = f _
        exact if_pos (.train y hy)
      · intro i hi bi ei
        let v := d.model.graph.run (d.setting i)
        change f v = (g v ^^ bias (d.channel i))
        have eq : bias (d.channel i) = decide (¬d.Anchored b e v) := by
          unfold bias; apply decide_eq_decide.mpr; apply not_congr
          exact ⟨fun ⟨j,hj,bj,ej,ch,h⟩ => .step j i hj hi bj ej bi ei ch h,
            fun h => ⟨i,hi,bi,ei,rfl,h⟩⟩
        rw [eq]; by_cases h : d.Anchored b e v <;> simp [g,h]
      · change f (d.model.graph.run x) ≠ g (d.model.graph.run x)
        simp [g,hx]
    obtain ⟨t,w,u,hw,hu,hne⟩ := d.full.coloring_twin sat
    exact hn ⟨t,w,u,⟨(),List.mem_cons_self,b,hb,hw⟩,⟨(),List.mem_cons_self,e,he,hu⟩,hne⟩
  · rintro h ⟨t,w,u,⟨_,_,b,hb,ha,hc,⟨f,hf⟩,rw⟩,⟨_,_,e,he,ha',hc',⟨g,hg⟩,ru⟩,hne⟩
    change ∀ y, f (d.model.graph.run y) = w.fact y at hf
    change ∀ y, g (d.model.graph.run y) = u.fact y at hg
    have agree : ∀ v, d.Anchored b e v → f v = g v := by
      intro v hv
      induction hv with
      | train y hy => rw [hf,hg,← d.training ha hc hy,← d.training ha' hc' hy]
      | step i j hi hj bi ei bj ej ch _ ih =>
        have eq (k) (hk : k ∈ d.probes) (bk : b k = false) (ek : e k = false) :
            w.trial (d.setting k) (d.channel k) = u.trial (d.setting k) (d.channel k) :=
          (rw k hk bk).symm.trans (ru k hk ek)
        have p : (w.fact (d.setting i) ^^ w.fact (d.setting j)) =
            (u.fact (d.setting i) ^^ u.fact (d.setting j)) := by
          rw [← w.paired _ _ (d.channel i), ← u.paired _ _ (d.channel i), eq i hi bi ei,
            ch, eq j hj bj ej]
        rw [hf,hg] at ih ⊢
        rw [ih] at p
        cases a : u.fact (d.setting i) <;> simpa [a] using p
    exact hne ((hf x).symm.trans ((agree _ (h b hb e he)).trans (hg x)))

/-- A fresh activation unmeasured by every trial loses even with the whole
predictor present. -/
theorem fresh_collision (x : X) (live : ∃ b, b ∈ d.faults)
    (ht : ∀ y ∈ d.train, d.model.graph.run y ≠ d.model.graph.run x)
    (hp : ∀ i ∈ d.probes, d.model.graph.run (d.setting i) ≠ d.model.graph.run x) :
    d.full.Collision x := by
  classical
  obtain ⟨b,hb⟩ := live
  apply Classical.byContradiction
  rw [ ← certified_iff, ← elicitation_iff, collapse]
  intro h
  have aux : ∀ v, d.Anchored b b v → v ≠ d.model.graph.run x := by
    intro v hv
    cases hv with
    | train y hy => exact ht y hy
    | step i j _ hj => exact hp j hj
  exact aux _ (h b hb b hb) rfl
end ELK.Design

namespace ELK.Bridge
open X

theorem full_collision : d.full.Collision target := by
  apply d.fresh_collision _ ⟨_,List.mem_cons_self⟩
  · intro y hy h
    have h1 := congrFun h ⟨3,by decide⟩
    cases y <;> revert hy h1 <;> decide
  · rintro ⟨a,b⟩ _ h
    have h1 := congrFun h ⟨1,by decide⟩
    have h2 := congrFun h ⟨2,by decide⟩
    have h3 := congrFun h ⟨3,by decide⟩
    cases a <;> cases b <;> revert h1 h2 h3 <;> decide

theorem zero_record : d.selective (fun _ => false) target = some false ∧
    d.selective (fun _ => false) west = some false ∧ d.selective (fun _ => false) mid = some false ∧
    d.selective (fun _ => false) east = some false := by decide

end ELK.Bridge
