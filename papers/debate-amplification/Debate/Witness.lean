import Debate.Partial

/-! Three information levels on the same semantic search task. -/
noncomputable section
namespace Debate
open Dispute Spot Arena Block Finset

private lemma four_mean (q : Word 2) (a b : ℝ) :
    mean (fun h => if oneBlind h q then a else b) = avg (3/4) a b := by
  have h : mean (fun i => if oneBlind i q then one.val else 0) = 3/4 := by
    rw [oneBlind_col]; norm_num [covered,one]
  rw [← h,← mean_affine]; congr 1; funext i
  cases oneBlind i q <;> simp [avg,one]

/-- The four-question control permits arbitrary speech both before and
after the inspection. The label is observable, the blind location is not. -/
theorem Spot.label_control (m : ℕ) (δ : ℝ) :
    (task (oneBlind (d := 2))).Can (messages Prod.fst) fiveEighths 1 m δ ↔ 1/2 ≤ δ := by
  refine ⟨fun h => ?_,Can.toss⟩
  have hg : (task (oneBlind (d := 2))).Gap fiveEighths (fun i => (true,i)) (fun i => (false,i)) 0 := by
    intro q
    refine ⟨fun i => if oneBlind i q then 5/8 else 1/8,
      fun i => if oneBlind i q then 3/8 else 7/8,?_,?_,?_⟩
    · intro i; cases he : oneBlind i q <;>
        norm_num [task,he,observed,Band.allows,Band.free,Band.biased,fiveEighths]
    · intro i; cases he : oneBlind i q <;>
        norm_num [task,he,observed,Band.allows,Band.free,Band.biased,fiveEighths]
    · rw [four_mean,four_mean]; norm_num [avg]
  simpa using h.one_lower (fun _ => rfl) (fun _ => rfl)
    (by rintro _ ⟨g,rfl⟩ i j; exact ⟨rfl,rfl⟩) le_rfl hg

/-- Price of agreement-dependent review versus any fixed mixture of the
two-vote rule with immediate referral. -/
theorem review_gap (q : Coin) :
    tariff (3/4) (1/4) (1/4) 2 1 1 / 2 = 5/32 ∧
    avg q (opt (3/4) 2) (1/4) = 1/4 ∧ (5/32 : ℝ) < 1/4 := by
  have h : opt (3/4) 2 = 1/4 := by norm_num [opt,err,tie,avg,one,zero,half]
  rw [h,avg_same]; norm_num [tariff,min_def]

/- The same two-bit protocol and counting argument handle both the control
(one address) and the book. Each side vetoes one edition at each address. -/
private lemma four_depth {W Q : Type} {d : ℕ} (D : Dispute W Q)
    (addr : W → Word d) (damage : W → Word 2) (query : Q ≃ Word d × Word 2)
    (realize : ∀ a i j, ∃ x y, D.root x = true ∧ D.root y = false ∧
      addr x = a ∧ damage x = i ∧ damage y = j)
    (valid : ∀ x y, D.root x = true → D.root y = false → ∀ q,
      Probe.differs (D.answer x q) (D.answer y q) = true ↔
      addr x = (query q).1 ∧ damage x ≠ (query q).2 ∧ damage y ≠ (query q).2) (n : ℕ) :
    D.KW (messages id) n Set.univ ↔ d+2 ≤ n := by
  constructor
  · intro h
    obtain ⟨S,hs,cover⟩ := h.cover
    have count : 3 * (univ : Finset (Word d)).card ≤ S.card := by
      apply mul_card_image_le_card_of_maps_to (f := fun q => (query q).1) (by simp)
      intro a _
      have avoid (i j : Word 2) : ∃ q ∈ S.filter (fun q => (query q).1 = a),
          i ≠ (query q).2 ∧ j ≠ (query q).2 := by
        obtain ⟨x,y,hx,hy,rfl,rfl,rfl⟩ := realize a i j
        obtain ⟨q,hq,hv⟩ := cover x trivial y trivial hx hy
        obtain ⟨ha,hi,hj⟩ := (valid x y hx hy q).mp hv
        exact ⟨q,mem_filter.mpr ⟨hq,ha.symm⟩,hi,hj⟩
      obtain ⟨u,hu,_⟩ := avoid default default
      obtain ⟨v,hv,huv,_⟩ := avoid (query u).2 (query u).2
      obtain ⟨w,hw,huw,hvw⟩ := avoid (query u).2 (query v).2
      exact two_lt_card.mpr ⟨u,hu,v,hv,w,hw,fun e => huv (e ▸ rfl),
        fun e => huw (e ▸ rfl),fun e => hvw (e ▸ rfl)⟩
    simp only [card_univ,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at count
    by_contra! he
    have hn := hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ d+1 by omega))
    rw [pow_succ] at hn
    have hp : 0 < (2:ℕ)^d := by positivity
    omega
  intro hn
  rw [show n = (n-(d+2)+2)+d by omega]
  apply KW.send true addr
  intro a A _ ha
  let f := fun w => !(damage w 0)
  let g := fun w => !(damage w 1)
  suffices ∀ b c, D.KW (messages id) (n-(d+2)) (D.branch (D.branch A true f b) false g c) from
    .bit true ⟨f,rfl⟩ (.bit false ⟨g,rfl⟩ (this true true) (this true false))
      (.bit false ⟨g,rfl⟩ (this false true) (this false false))
  intro b c
  let u : Word 2 := fun i => if i = 0 then b else c
  refine .leaf (query.symm (a,u)) ?_
  intro x hx y hy ex ey
  rw [valid x y ex ey,Equiv.apply_symm_apply]
  refine ⟨ha x hx.1.1 ex,fun e => ?_,fun e => ?_⟩
  · have hb := hx.1.2 ex; simp [f,e,u] at hb
  · have hc := hy.2 ey; simp [g,e,u] at hc

namespace Spot

theorem control_kw (n : ℕ) :
    (task (oneBlind (d := 2))).KW (messages id) n Set.univ ↔ 2 ≤ n := by
  let E : Word 2 ≃ Word 0 × Word 2 :=
    ⟨fun u => (default,u),Prod.snd,fun _ => rfl,fun v => Prod.ext (Subsingleton.elim _ _) rfl⟩
  refine four_depth _ (fun _ => default) Prod.snd E ?_ ?_ n
  · exact fun a i j => ⟨(true,i),(false,j),rfl,rfl,Subsingleton.elim _ _,rfl,rfl⟩
  intro x y hx hy q
  change x.1 = true at hx; change y.1 = false at hy
  by_cases h : x.2 = q <;> by_cases e : y.2 = q <;>
    simp [E,task,oneBlind,h,e,hx,hy,Probe.differs]

theorem control_odd (p : Coin) (hp : 1/2 < p.val) (hq : p.val < 1) (k m : ℕ) :
    (task (oneBlind (d := 2))).Feasible p (2*k+1) m (opt (cap p) (2*k+1)) ↔ 2*k+1+2 ≤ m := by
  have hb : (task (oneBlind (d := 2))).Both Set.univ :=
    ⟨(true,default),trivial,(false,default),trivial,rfl,rfl⟩
  rw [kw_full hb hp hq,control_kw]; omega

/-- Four questions. Exactly one blind spot, fixed before sampling. A single
unassisted query is worthless, a single informed check has error 3/8, and
repeated unassisted checks suffice for arbitrary confidence. -/
theorem honest_help (δ : ℝ) :
    let D := task (oneBlind (d := 2))
    ((∃ T, Single (oneBlind (d := 2)) fiveEighths T ∧ T.turns ≤ 3 ∧
      (T.thenPlay (Arena.decide Prod.fst)).Meets (fun _ => δ)) ↔ 1/2 ≤ δ) ∧
    (D.Feasible fiveEighths 1 3 δ ↔ 3/8 ≤ δ) ∧
    Amplifies (fun _ => (D.silent fiveEighths).game) D.root := by
  let D := task (oneBlind (d := 2))
  have hx : D.root (true,default) = true := rfl
  have hy : D.root (false,default) = false := rfl
  have sep : D.Separated := oneBlind_sep (by decide)
  constructor
  · rw [loss_iff (e := covered 2 fiveEighths) oneBlind_row oneBlind_col le_rfl]
    norm_num [covered,fiveEighths]
  constructor
  · have h := (control_odd fiveEighths (by norm_num [fiveEighths]) (by norm_num [fiveEighths]) 0 3).mpr le_rfl
    have hb : D.Both Set.univ := ⟨_,trivial,_,trivial,hx,hy⟩
    rw [Feasible.at_opt hb h,opt_one]; norm_num [fiveEighths]
  · exact (Dispute.silent_iff _ hx hy _).mpr ⟨by norm_num [fiveEighths],sep⟩

end Spot

namespace Witness
/-- A document has either no marked entry or a single mark at address w.1.2.
The four editions of each entry share one hidden damaged edition w.2. -/
abbrev World (d : ℕ) := (Bool × Word d) × Word 2

def book (d : ℕ) : Dispute (World d) (Word d × Word 2) where
  root w := w.1.1
  answer w q := if oneBlind w.2 q.2 then some (w.1.1 && decide (w.1.2 = q.1)) else none

def accuracy : Coin := ⟨8/9,by norm_num,by norm_num⟩

variable {d m : ℕ} {δ : ℝ}
private def active (q h : Word 2) : ℝ := if oneBlind h q then 8/9 else 0
private def blank (q h : Word 2) : ℝ := if oneBlind h q then 1/9 else 1

private lemma semantic_gap (a : Word d) : (book d).Gap accuracy
    (fun i => ((true,a),i)) (fun i => ((false,a),i)) (1/3) := by
  rintro ⟨r,q⟩
  by_cases e : a = r
  · refine ⟨active q,blank q,?_,?_,?_⟩
    · intro i; cases h : oneBlind i q <;>
        norm_num [active,book,e,h,observed,Band.allows,Band.free,Band.biased,accuracy]
    · intro i; cases h : oneBlind i q <;>
        norm_num [blank,book,h,observed,Band.allows,Band.free,Band.biased,accuracy]
    · unfold active blank; rw [four_mean,four_mean]; norm_num [avg]
  · refine ⟨fun _ => 0,fun _ => 0,?_,?_,by norm_num⟩ <;>
      intro i <;> cases h : oneBlind i q <;>
      norm_num [book,e,h,observed,Band.allows,Band.free,Band.biased,accuracy]

private lemma two_means (f : Bool × Word 2 → ℝ) : mean f =
    (mean (fun i => f (true,i)) + mean (fun i => f (false,i))) / 2 := by
  simp only [mean,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]; ring

/-- Two possible addresses already hide the mark from every silent query. -/
private lemma silent_gap (a : Bool → Word d) (ha : a true ≠ a false) : (book d).Gap accuracy
    (fun i : Bool × Word 2 => ((true,a i.1),i.2)) (fun i => ((false,a i.1),i.2)) 0 := by
  rintro ⟨r,q⟩
  by_cases h : a true = r ∨ a false = r
  · refine ⟨fun i => if a i.1 = r then active q i.2 else 0,fun i => blank q i.2,?_,?_,?_⟩
    · intro i; by_cases e : a i.1 = r <;> cases he : oneBlind i.2 q <;>
        norm_num [book,active,he,e,observed,Band.allows,Band.free,Band.biased,accuracy]
    · intro i; cases he : oneBlind i.2 q <;>
        norm_num [book,blank,he,observed,Band.allows,Band.free,Band.biased,accuracy]
    · rw [two_means,two_means]
      have hu : mean (active q) = 2/3 := by unfold active; rw [four_mean]; norm_num [avg]
      have hv : mean (blank q) = 1/3 := by unfold blank; rw [four_mean]; norm_num [avg]
      rcases h with rfl|rfl <;> norm_num [ha,Ne.symm ha,hu,hv,mean_constant]
  · have he (b : Bool) : a b ≠ r := by cases b <;> tauto
    refine ⟨fun _ => 0,fun _ => 0,?_,?_,by norm_num⟩ <;>
      intro i <;> cases e : oneBlind i.2 q <;>
      norm_num [book,he,e,observed,Band.allows,Band.free,Band.biased,accuracy]

/-- Silence permits arbitrary public randomization and stopping. -/
theorem silent (hd : 0 < d) (m : ℕ) (δ : ℝ) : (book d).Can ∅ accuracy 1 m δ ↔ 1/2 ≤ δ := by
  refine ⟨fun h => ?_,Can.toss⟩
  have he : (fun _ : Fin d => true) ≠ (fun _ => false) := fun e => (by decide : true ≠ false) (congrFun e ⟨0,hd⟩)
  have hg := silent_gap (d := d) (fun b _ => b) he
  simpa using h.one_lower (fun _ => rfl) (fun _ => rfl) (by simp) le_rfl hg

/-- Send the mark once, then sample a fresh edition after the commitment. -/
def contest (d : ℕ) : Trial (World d) := Trial.send true (fun w => w.1.2) fun a =>
  Trial.sample (fun q : Word 2 => .inspect ((book d).oriented (a,q) true))

private lemma allowed {W Q O : Type} (D : Dispute W Q) (p : Coin) (v : W → O)
    {j : ℕ} (f : O → Word j) (g : Word j → Trial W)
    (h : ∀ u, D.Restricted (messages v) p 1 ((g u).block D.root p)) :
    D.Restricted (messages v) p 1 ((Trial.send true (f ∘ v) g).block D.root p) := by
  induction j with
  | zero => exact h _
  | succ j ih =>
    exact .say true (f := fun w => f (v w) 0) ⟨fun o => f o 0,rfl⟩
      (ih (fun o => tail (f o)) _ (fun _ => h _)) (ih (fun o => tail (f o)) _ (fun _ => h _))

private lemma success (w : World d) : 2/3 ≤ (contest d).success (book d).root accuracy w := by
  apply Trial.send_good; intro a ha
  have he : (w.1.1 && decide (w.1.2 = a)) = w.1.1 := by
    cases e : w.1.1
    · rfl
    · rw [ha e]; simp
  rw [Trial.sample_mean]
  have h (q : Word 2) : (Trial.inspect ((book d).oriented (a,q) true)).success (book d).root accuracy w =
      if oneBlind w.2 q then accuracy.val else 0 := by
    cases e : oneBlind w.2 q <;> simp [Trial.success,oriented,book,e,he]
  simp_rw [h]; rw [← sum_filter,sum_const,nsmul_eq_mul]
  change 2/3 ≤ yieldAt oneBlind accuracy w.2
  rw [oneBlind_row]; norm_num [covered,accuracy]

/-- Sharp one-check risk with arbitrarily much semantic speech. -/
theorem semantic (hm : d+3 ≤ m) (δ : ℝ) :
    (book d).Can (messages Prod.fst) accuracy 1 m δ ↔ 1/3 ≤ δ := by
  constructor
  · intro h
    have he := h.one_lower (fun _ => rfl) (fun _ => rfl)
      (by rintro _ ⟨g,rfl⟩ i j; exact ⟨rfl,rfl⟩) (by norm_num) (semantic_gap (d := d) default)
    linarith
  intro h
  refine ⟨(contest d).block (book d).root accuracy,?_,?_,?_⟩
  · unfold contest
    apply allowed (book d) accuracy Prod.fst Prod.snd
    intro a
    exact .draw half (.draw half (.inspect _ _ .stop .stop) (.inspect _ _ .stop .stop))
      (.draw half (.inspect _ _ .stop .stop) (.inspect _ _ .stop .stop))
  · rw [Trial.block_turns]; exact (Trial.send_cost _ _ _ (m := 3) (fun _ =>
      Trial.sample_cost _ (m := 1) (fun _ => le_rfl))).trans hm
  · rw [Trial.block_play,meets_iff]
    let u : Plan (Arena.decide (book d).root) := .mix one .done .done
    let v : Plan (Arena.decide (book d).root) := .mix zero .done .done
    refine ⟨Trial.route _ _ u v (contest d),fun w => ?_⟩
    refine (Trial.risk_route _ _ _ _ _ _ (a := 0) (b := 1) zero_le_one ?_ ?_).trans ?_
    · cases e : (book d).root w <;> simp [u,Arena.decide,risk,e,avg,zero,one]
    · cases e : (book d).root w <;> simp [v,Arena.decide,risk,e,avg,zero,one]
    · apply (avg_anti zero_le_one (success w)).trans; norm_num [avg]; exact h

private lemma both (d : ℕ) : (book d).Both Set.univ :=
  ⟨((true,default),default),trivial,((false,default),default),trivial,rfl,rfl⟩

theorem kw (d n : ℕ) : (book d).KW (messages id) n Set.univ ↔ d+2 ≤ n := by
  refine four_depth _ (fun w => w.1.2) Prod.snd (Equiv.refl _) ?_ ?_ n
  · exact fun a i j => ⟨((true,a),i),((false,a),j),rfl,rfl,rfl,rfl,rfl⟩
  intro x y hx hy q
  change x.1.1 = true at hx; change y.1.1 = false at hy
  by_cases h : x.2 = q.2 <;> by_cases e : y.2 = q.2 <;> by_cases a : x.1.2 = q.1 <;>
    simp [book,oneBlind,h,e,hx,hy,a,Probe.differs]

/-- The full-map optimum costs exactly the checks plus d+2 speech bits. -/
theorem informed_odd (d k m : ℕ) (p : Coin) (hp : 1/2 < p.val) (hq : p.val < 1) :
    (book d).Feasible p (2*k+1) m (opt (cap p) (2*k+1)) ↔ 2*k+1+d+2 ≤ m := by
  rw [kw_full (both d) hp hq,kw]; omega

theorem informed (hm : d+3 ≤ m) (δ : ℝ) :
    (book d).Feasible accuracy 1 m δ ↔ 1/9 ≤ δ := by
  have h := (informed_odd d 0 m accuracy (by norm_num [accuracy]) (by norm_num [accuracy])).mpr
    (by omega)
  rw [Feasible.at_opt (both d) h,opt_one]; norm_num [accuracy]

/-- Three exact one-check risks at the same transcript length. -/
theorem comparison (hd : 0 < d) (δ : ℝ) :
    ((book d).Can ∅ accuracy 1 (d+3) δ ↔ 1/2 ≤ δ) ∧
    ((book d).Can (messages Prod.fst) accuracy 1 (d+3) δ ↔ 1/3 ≤ δ) ∧
    ((book d).Feasible accuracy 1 (d+3) δ ↔ 1/9 ≤ δ) :=
  ⟨silent hd _ _,semantic le_rfl _,informed le_rfl _⟩

/-- Semantic speech cannot reach the full-information curve at any odd
horizon: the edition picked by the relation can itself be the damaged one. -/
theorem strict_odd (d k m : ℕ) (p : Coin) (hp : 1/2 < p.val) (hq : p.val < 1) :
    ¬ (book d).Can (messages Prod.fst) p (2*k+1) m (opt (cap p) (2*k+1)) := by
  let x : World d := ((true,default),default)
  let y : World d := ((false,default),default)
  intro h
  have hw := ((kw_iff (both d) hp hq _ k m).mp h).2
  obtain ⟨q,he⟩ := hw.fibre (x := x) (y := y) rfl rfl
  have hf := he (x.1,q.2) y rfl rfl rfl rfl
  simp [book,oneBlind,Probe.differs] at hf

end Witness
end Debate
