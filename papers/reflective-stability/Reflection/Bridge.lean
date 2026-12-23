import Reflection.Delegation

/-! Propagate both ends of a payoff interval through signed evidence, then
realize the extremal vector without changing a single successor's proof search. -/
noncomputable section
namespace Reflection.Market
open Set
variable {S E : Type*} (M : Market S E) (r : Oracle E) (l h : S → ℝ)

def Compatible := M.Solvent r ∧ ∀ u v, l u - M.price r u v ≤ h v

def low (v : S) := sSup (range fun u => l u - M.price r u v)
def high (u : S) := sInf (range fun v => h v + M.price r u v)
def clipped (o v : S) := min (M.price r o v) (M.high r h o - M.low r l v)

variable {M r l h} {V : S → ℝ}

theorem Potential.enclose (p : M.Potential r V) (i : ∀ u, V u ∈ Icc (l u) (h u)) :
    M.Compatible r l h ∧ ∀ o v, V o - V v ≤ M.clipped r l h o v := by
  have left (v) : M.low r l v ≤ V v := by
    apply csSup_le ⟨_,mem_range_self v⟩
    rintro _ ⟨u,rfl⟩; linarith [(i u).1,p.le_price u v]
  have right (u) : V u ≤ M.high r h u := by
    apply le_csInf ⟨_,mem_range_self u⟩
    rintro _ ⟨v,rfl⟩; linarith [(i v).2,p.le_price u v]
  exact ⟨⟨p.solvent,fun u v => by linarith [(i u).1,(i v).2,p.le_price u v]⟩,
    fun o v => le_min (p.le_price o v) (sub_le_sub (right o) (left v))⟩

/-- Raise the least feasible vector by a distance cone until the origin hits
its ceiling. The same vector maximizes all losses from that origin. -/
theorem Compatible.attain (g : M.Compatible r l h) (o : S) :
    ∃ V, M.Potential r V ∧ (∀ u, V u ∈ Icc (l u) (h u)) ∧
      ∀ v, V o - V v = M.clipped r l h o v := by
  let D := M.price r
  let L := M.low r l
  let a := M.high r h o
  have under (u v) : l u - D u v ≤ L v := by
    apply le_csSup _ (mem_range_self u)
    exact ⟨h v,by rintro _ ⟨w,rfl⟩; exact g.2 w v⟩
  have above (v) : a ≤ h v + D o v := by
    apply csInf_le _ (mem_range_self v)
    exact ⟨l o,by rintro _ ⟨u,rfl⟩; exact sub_le_iff_le_add.mp (g.2 o u)⟩
  have hl (v) : L v ≤ h v := by
    apply csSup_le ⟨_,mem_range_self v⟩
    rintro _ ⟨u,rfl⟩; exact g.2 u v
  have lp : M.Potential r L := by
    intro u v c e
    apply sub_le_iff_le_add'.mpr
    apply csSup_le ⟨_,mem_range_self u⟩
    rintro _ ⟨w,rfl⟩
    have step : D w v ≤ D w u + c := g.1.price_arc w e
    change l w - D w u ≤ _; linarith [under w v]
  have la : L o ≤ a := by
    apply le_csInf ⟨_,mem_range_self o⟩
    rintro _ ⟨v,rfl⟩; linarith [lp.le_price o v,hl v]
  let V := fun v => max (L v) (a - D o v)
  have diag (v) : D v v = 0 := g.1.price_self v
  refine ⟨V,?_,?_,?_⟩
  · intro u v c e
    apply sub_le_iff_le_add'.mpr
    have step : D o v ≤ D o u + c := g.1.price_arc o e
    have m₁ : L v ≤ V v := le_max_left _ _
    have m₂ : a - D o v ≤ V v := le_max_right _ _
    exact max_le (by linarith [lp e]) (by linarith)
  · intro u
    have lu := under u u
    rw [diag,sub_zero] at lu
    exact ⟨le_max_of_le_left lu,max_le (hl u) (by linarith [above u])⟩
  · intro v
    change V o - V v = min (D o v) (a - L v)
    simp only [V,diag,sub_zero,max_eq_right la]
    rcases le_total (L v) (a - D o v) with hv|hv
    · rw [max_eq_right hv,min_eq_left (by linarith : D o v ≤ a - L v)]; ring
    · rw [max_eq_left hv,min_eq_right (by linarith : a - L v ≤ D o v)]
end Reflection.Market

namespace Reflection.Delegation.Bridge
open Market Set
variable {S B : Type} {d : ℕ} (C : Table S d) (probe : S → S × Bool)
  (r : Oracle (S × Bool))

/-- Fixed before observing any rates. The residual branch alone must fund
the score promised to the proof checker, even at a pure yes on the probe. -/
def source (c : S → Prob) : Code S (S × Bool) B := fun s =>
  .toss half (.liar (.inl (probe s))) (.coin (c s))

def Family (P : Code S (S × Bool) B) :=
  ∃ c, (∀ s, 2 * (pay C s : ℝ) ≤ c s) ∧ P = source probe c

def lo (s : S) := (1 - (r (probe s) : ℝ))/2 + pay C s
def hi (s : S) := (1 - (r (probe s) : ℝ))/2 + 1/2

lemma value (c : S → Prob) (x : Oracle ((S × Bool) ⊕ B)) (s : S) :
    val (source probe c) x s = (1 - (x (.inl (probe s)) : ℝ))/2 + (c s : ℝ)/2 := by
  simp only [val,source,Program.run,Program.run_liar,half,mix]; ring

variable {C probe r} {P : Code S (S × Bool) B} {x : Oracle ((S × Bool) ⊕ B)}
  {A : Background S (S × Bool) B}

lemma Family.bounds (hp : Family C probe P) (hx : ∀ e, x (.inl e) = r e) (s : S) :
    val P x s ∈ Icc (lo C probe r s) (hi probe r s) := by
  obtain ⟨c,hc,rfl⟩ := hp
  rw [value,hx]; unfold lo hi
  constructor <;> linarith [hc s,(c s).2.2]

/-- The installed certificate keeps its interpretation at *every* oracle,
including those that would fail calibration. -/
theorem Family.delegate [DecidableEq S] (hp : Family C probe P) (e : S × Bool)
    (he : check C e = true) (x : Oracle ((S × Bool) ⊕ B)) (n : ℕ) :
    (review C).licensed e ∧ ((C e.1).reserve : ℝ)/(d+1) ≤
      (execute C (dest C e) n).eval (fun i => x (.inl i)) (val P x) := by
  have hl := authorizes C e he
  refine ⟨hl,(eval_lower C ((license_iff C e).mp hl) _ n).trans (Plan.mono _ _ ?_)⟩
  intro s
  refine le_trans ?_ (hp.bounds (x := x) (r := fun i => x (.inl i)) (fun _ => rfl) s).1
  exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr (x _).2.2) (by norm_num))

/-- Invert all residual biases before solving the background. The oracle
extension sees the actual table; only the prescribed coordinates enter it. -/
theorem realize (A : Background S (S × Bool) B) {V : S → ℝ}
    (hv : ∀ s, V s ∈ Icc (lo C probe r s) (hi probe r s))
    (p : (market C).Potential r V) :
    ∃ P x, Family C probe P ∧ (market C).Fits A r P x ∧ val P x = V := by
  let c : S → Prob := fun s => ⟨2 * V s - (1 - (r (probe s) : ℝ)),by
    obtain ⟨hl,hh⟩ := hv s; unfold lo at hl; unfold hi at hh
    constructor <;> linarith [(pay C s).2.1]⟩
  let P : Code S (S × Bool) B := source probe c
  obtain ⟨x,he,hb⟩ := reflective_extension (Sum.elim ((market C).compare P) (A P))
    (range Sum.inl) (Sum.elim r (fun _ => 0))
  have hx (e) : x (.inl e) = r e := he _ (mem_range_self e)
  have eq : val P x = V := by
    funext s; unfold P; rw [value,hx]; simp only [c]; ring
  refine ⟨P,x,⟨c,?_,rfl⟩,⟨hx,?_,fun b => hb (.inr b) (by simp)⟩,eq⟩
  · intro s; have hl := (hv s).1; unfold lo at hl; simp only [c]; linarith
  · intro e; rw [honest_iff,hx]; unfold loss; rw [eq]
    exact ⟨fun h => p (.yes e h),fun h => p (.no e h)⟩

/-- A single factory for every fitted table in this language. Replacing
the residual by the target probe rate makes *every* value 1/2 there and
translates each comparison by a constant at all other oracles. On an edge
outside the tie budget the true comparison already forces the right answer. -/
theorem Family.machines (hp : Family C probe P) (hf : (market C).Fits A r P x) :
    ∃ I, (market C).Accurate P I ∧ Reflective (Sum.elim I (A P)) x ∧
      ∀ e, ∃ p, (I e).law = Step.law Program.machine (.inr (p,true)) := by
  obtain ⟨c,_,rfl⟩ := hp
  let T := source (B := B) probe c
  let U := source (B := B) probe (fun s => r (probe s))
  let M := market C
  let ok := fun e => |loss T x (M.src e) (M.dst e)| ≤ 1/4
  let Q := fun e => if ok e then U else T
  let I := fun e => M.compare (Q e) e
  have tie (s) : val U x s = 1/2 := by unfold U; rw [value,hf.profile]; ring
  have shift (w : Oracle ((S × Bool) ⊕ B)) (s) :
      val U w s - val T w s = 1/2 - val T x s := by
    unfold U T; rw [value,value,value,hf.profile]; ring
  refine ⟨I,?_,?_,fun e => ⟨_,Program.compile _ _⟩⟩
  · intro e
    refine ⟨rfl,fun w => ⟨by simp [I,Market.compare,Program.test,Query.total],?_⟩⟩
    change |(M.compare (Q e) e).law.mass w true - (M.compare T e).law.mass w true| ≤ 1/8
    rw [compare_probability,compare_probability]; unfold Q; split
    · rename_i h
      change |loss T x (M.src e) (M.dst e)| ≤ 1/4 at h
      rw [abs_le] at h; rw [abs_le]; unfold loss at *
      constructor <;> linarith [shift w (M.src e),shift w (M.dst e)]
    · norm_num
  · rintro (e|b)
    · change (M.compare (Q e) e).Honest x (.inl e) 0
      have h := hf.judged e
      change (M.compare T e).Honest x (.inl e) (1/8) at h
      have formula (W : Code S (S × Bool) B) :
          (M.compare W e).Honest x (.inl e) 0 ↔
            ((1:ℝ)/2 < (1 - loss W x (M.src e) (M.dst e))/2 → x (.inl e) = 1) ∧
            ((1 - loss W x (M.src e) (M.dst e))/2 < 1/2 → x (.inl e) = 0) := by
        rw [← compare_probability, Query.honest_iff_of_total _ _ _ _
          (by simp [Market.compare,Program.test,Query.total])]; rw [add_zero,sub_zero]; rfl
      rw [formula]; unfold Q; split
      · norm_num [loss,tie]
      · rename_i bad
        change ¬ |loss T x (M.src e) (M.dst e)| ≤ 1/4 at bad
        rw [abs_le,not_and_or] at bad
        rw [Query.honest_iff_of_total _ _ _ _ (by simp [Market.compare,Program.test,Query.total]),
          compare_probability] at h
        change ((1:ℝ)/2 + 1/8 < _ → _) ∧ (_ < (1:ℝ)/2 - 1/8 → _) at h
        constructor
        · intro; apply h.1; rcases bad with h'|h' <;> linarith
        · intro; apply h.2; rcases bad with h'|h' <;> linarith
    · exact hf.context b

variable (C probe r) [DecidableEq S]

def frontier (o : S) (n : ℕ) :=
  (execute C o n).eval r ((market C).clipped r (lo C probe r) (hi probe r) o)

/-- The same payoff code, rates, background completion and certified choices
attain all the finite-horizon maxima from o. -/
theorem simultaneous (A : Background S (S × Bool) B) (o : S)
    (g : (market C).Compatible r (lo C probe r) (hi probe r)) :
    ∃ P x, Family C probe P ∧ (market C).Fits A r P x ∧
      ∀ n, (execute C o n).regret P x = frontier C probe r o n := by
  obtain ⟨V,p,i,e⟩ := g.attain o
  obtain ⟨P,x,hp,hf,hv⟩ := realize A i p
  refine ⟨P,x,hp,hf,fun n => ?_⟩
  rw [Plan.regret_eq _ hf]; unfold loss; rw [hv,funext e]; rfl

theorem sharp_iff (A : Background S (S × Bool) B) (o : S) (n : ℕ) (b : ℝ) :
    ((∃ P x, Family C probe P ∧ (market C).Fits A r P x) ∧
      ∀ P x, Family C probe P → (market C).Fits A r P x → (execute C o n).regret P x ≤ b) ↔
    (market C).Compatible r (lo C probe r) (hi probe r) ∧ frontier C probe r o n ≤ b := by
  constructor
  · rintro ⟨⟨P,x,hp,hf⟩,hu⟩
    have g := (hf.potential.enclose (hp.bounds hf.profile)).1
    obtain ⟨T,y,ht,hy,he⟩ := simultaneous C probe r A o g
    exact ⟨g,(he n).symm.trans_le (hu T y ht hy)⟩
  · rintro ⟨g,h⟩
    obtain ⟨T,y,ht,hy,_⟩ := simultaneous C probe r A o g
    refine ⟨⟨T,y,ht,hy⟩,fun P x hp hf => ?_⟩
    rw [Plan.regret_eq _ hf]
    exact (Plan.mono _ _ ((hf.potential.enclose (hp.bounds hf.profile)).2 o)).trans h
end Reflection.Delegation.Bridge
