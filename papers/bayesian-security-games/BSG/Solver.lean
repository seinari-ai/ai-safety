module

public import BSG.Near
public import BSG.Bisect
public import BSG.Learn
public import BSG.Auction
public import BSG.Recover
public import BSG.Profile
public import BSG.BitMachine

/-! The two nested searches and the linear correction. Every algorithmic
existential is eliminated before the next input is introduced: the same
polynomial-time machine works for all games, including all bit precisions. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796» Groundwork Precision

abbrev Stage := GameInput × ℚ

def Oracle (a : GameInput → ℕ) (get : Stage → MatrixQ) : Prop :=
  PolyT get ∧ ∀ g t, Tame g (a g) → Assignment g (get (g,t)) ∧
    Responds g (a g) t (get (g,t)) (a g * delta g (a g))

theorem oracle {a : GameInput → ℕ} (ha : PolyT a) : ∃ get, Oracle a get := by
  obtain ⟨auction,hauc⟩ := exists_auction
  let n (x : Stage) := grid x.1 (a x.1)
  let tol (x : Stage) := (a x.1:ℚ) * delta x.1 (a x.1)
  let Q (p : Stage × Menu) := MenuQuery.query auction p.1.1 (a p.1.1) p.1.2 (n p.1) (tol p.1) p.2
  have hn : PolyT n := poly_grid PolyT.id'.fst (ha.comp PolyT.id'.fst)
  have ht : PolyT tol := by unfold tol; fun_prop
  have hq : PolyT Q := MenuQuery.poly_query hauc.1 PolyT.id'.fst.fst
    (ha.comp PolyT.id'.fst.fst).natCastQ PolyT.id'.fst.snd (hn.comp PolyT.id'.fst)
    (ht.comp PolyT.id'.fst) PolyT.id'.snd
  have hm : Unary fun x : Stage => x.1.numTargets := Unary.of_length PolyT.id'.fst.snd.fst
  obtain ⟨choose,hpoly,hchoose⟩ := exists_learner (fun x => 3*n x)
    (fun x => witnessCount x.1) Q ((PolyT.const 3).mul hn) ((hm.add (Unary.const 1)).mul hm) hq
  let run (x : Stage) (M : Menu) := MenuQuery.trial auction x.1 (a x.1) x.2 (n x) M
  refine ⟨fun x => run x (choose x), MenuQuery.poly_trial hauc.1 PolyT.id'.fst
    (ha.comp PolyT.id'.fst).natCastQ PolyT.id'.snd hn hpoly,?_⟩
  intro g t H
  have he := grid_error H.one g
  have hlearn : Learnable (3*n (g,t)) (witnessCount g) (fun M => Q ((g,t),M)) :=
    grid_learnable H (grid_pos H.pos g) he.1 he.2 (run (g,t))
      (fun M => (Q ((g,t),M)).1) (MenuQuery.run hauc H t _) (fun _ => MenuQuery.test_iff.mpr)
  exact ⟨(MenuQuery.run hauc H t _ _).1,MenuQuery.test_iff.mp (hchoose (g,t) hlearn).2⟩

section Search
variable (a : GameInput → ℕ) (get : Stage → MatrixQ)

def trialAt (g : GameInput) (k : ℕ) := get (g,threshold g (a g) k)

def enough (g : GameInput) (k : ℕ) :=
  decide ((g.1:ℚ) ≤ spent g (a g) (threshold g (a g) k) (trialAt a get g k))

def pivot (g : GameInput) := Bisect.search (high g (a g)) (enough a get g)

def approx (g : GameInput) :=
  let k := pivot a get g
  allocation g (a g) (threshold g (a g) k) (trialAt a get g k)

variable {a get}

theorem poly_approx (ha : PolyT a) (hget : PolyT get) : PolyT (approx a get) := by
  have ig : PolyT (fun p : GameInput × ℕ => p.1) := PolyT.id'.fst
  have ia := ha.comp ig
  have th := poly_threshold ig ia PolyT.id'.snd
  have ht : PolyT fun p : GameInput × ℕ => trialAt a get p.1 p.2 := hget.comp (ig.prodMk th)
  have hp : PolyT fun p : GameInput × ℕ => enough a get p.1 p.2 :=
    PolyT.decide_leQ ig.fst.natCastQ (poly_spent ig ia.natCastQ th ht)
  have hk : PolyT (pivot a get) := Bisect.poly (query := fun p => enough a get p.1 p.2)
    (poly_high PolyT.id' ha) hp
  exact poly_allocation PolyT.id' ha.natCastQ (poly_threshold PolyT.id' ha hk)
    (ht.comp (PolyT.id'.prodMk hk))

theorem Oracle.near (h : Oracle a get) (g : GameInput) {ε : ℚ}
    (H : Accurate g (a g) ε) : Near g (approx a get g) ε := by
  let k := pivot a get g
  let t (i : ℕ) := threshold g (a g) i
  let q (i : ℕ) := trialAt a get g i
  have h0 := H.toTame
  obtain ⟨b,hb⟩ := h.2 g (t k) h0
  obtain ⟨c,hc⟩ := h.2 g (t (k+1)) h0
  have hs := Bisect.spec (high_pos h0.pos g) (enough a get g)
  have hl : k = 0 ∨ enough a get g k = true := hs.2.1
  have hu : k + 1 = high g (a g) ∨ enough a get g (k+1) = false := hs.2.2
  have hlow : (g.1:ℚ) ≤ spent g (a g) (t k) (q k) := by
    rcases hl with hl | hl
    · have ht : t k = -1 := by rw [hl]; exact lower g _
      rw [ht]; exact b.spent_lower h0
    · exact of_decide_eq_true hl
  have hupp : spent g (a g) (t (k+1)) (q (k+1)) ≤ (g.1:ℚ) := by
    rcases hu with hu | hu
    · have ht : t (k+1) = a g := by rw [hu]; exact upper h0.pos g
      rw [ht]; exact c.spent_upper h0
    · exact (lt_of_not_ge (of_decide_eq_false hu)).le
  have hcomp := b.spent_step c h0 (step h0.pos g k).le hb hc
  exact b.near H hb hlow (hcomp.trans (add_le_add_left hupp _))

end Search

/-- Compose a uniform threshold oracle with the exact rational repair. -/
theorem uniform_solver : ∃ solve : GameInput → EquilibriumOutput,
    PolyT solve ∧ ∀ (g : GameInput), g.Valid → g.IsBayesNash (solve g) := by
  obtain ⟨k,recover,hr⟩ := exists_recovery
  obtain ⟨bits,correct,hbits,hcorr,hfix⟩ := profile_reduction k recover hr
  have hm : PolyT (magnitude bits) := poly_magnitude hbits PolyT.id'
  obtain ⟨get,h⟩ := oracle hm
  exact ⟨_,hcorr.comp (PolyT.id'.prodMk (poly_approx hm h.1)),
    fun g v => hfix g _ v (h.near g (accurate bits v))⟩

end BSG
