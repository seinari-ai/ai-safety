import Universal.Detection
import Universal.Cover
import Universal.Segments

/-! # Relative faces are the entire obstruction to countable coverage
We need neither openness nor any regularity of Γ. A midpoint gives a strict
bend. A finite tuple of laws in the rival cell excludes limiting rows at infinity.
The resulting open condition gives a countable cover of all such transfers.
-/
noncomputable section
open Set Filter MeasureTheory Elicitation Topology TopologicalSpace
open scoped Classical
namespace Universal
open Selection

variable {Y R : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)} {Γ : P → R}

theorem ConvexFamily.midpoints (h : ConvexFamily P) : Midpoints P := by
  intro p q
  let t : MixParam := ⟨1/2,by constructor <;> norm_num⟩
  refine ⟨h.path p q t,fun f => ?_⟩
  change (∫ y, f.val y ∂p.val.toMeasure) + (∫ y, f.val y ∂q.val.toMeasure) =
    2 * ∫ y, f.val y ∂(blend p.val q.val t).toMeasure
  rw [integral_blend (f.property.2 p) (f.property.2 q)]
  change _ = 2 * ((1-1/2) * _ + 1/2 * _)
  ring

theorem bend (mid : Midpoints P) (ir : Irreversible (weakDrift Γ)) (p q : P) (ne : Γ p ≠ Γ q) :
    ∃ (g : Witness Γ) (m : P),
      expect p (g.val (Γ p)) + expect q (g.val (Γ q)) < 2 * expect m (g.val (Γ m)) ∧
      ∀ f : Tests P, expect p f + expect q f = 2 * expect m f := by
  obtain ⟨m,hm⟩ := mid p q
  have strict (u : P) (h : Γ u ≠ Γ m) : ∃ g : Witness Γ,
      expect u (g.val (Γ u)) < expect u (g.val (Γ m)) := by
    obtain ⟨g,hg,hs⟩ := expose ⟨(u,m),h⟩ (ir _)
    exact ⟨⟨g,hg⟩,sub_pos.mp hs⟩
  by_cases eq : Γ p = Γ m
  · obtain ⟨g,hg⟩ := strict q (fun h => ne (eq.trans h.symm))
    exact ⟨g,m,(add_lt_add_of_le_of_lt (weak_expect g.property p m) hg).trans_eq (hm _),hm⟩
  · obtain ⟨g,hg⟩ := strict p eq
    exact ⟨g,m,(add_lt_add_of_lt_of_le hg (weak_expect g.property q m)).trans_eq (hm _),hm⟩

variable [Fintype Y] [MeasurableSingletonClass Y]
namespace Faces

def rows (g : Witness Γ) (r : R) := (g.val r).val

theorem eval (g : Witness Γ) (p : P) (r : R) : pos p ⬝ᵥ rows g r = expect p (g.val r) :=
  atomDot _ _

variable {M : Submodule ℝ (V Y)}

abbrev K (g : Witness Γ) (M : Submodule ℝ (V Y)) := upperRay pos Γ univ (rows g) M

/-- It suffices to test against the original active rows. -/
def hit (g : Witness Γ) (z : V Y) (v : Ray Y) :=
  ∀ a : P, z ⬝ᵥ v.1 ≤ v.2 * (z ⬝ᵥ rows g (Γ a))

omit [MeasurableSingletonClass Y] in
theorem closed_hit {T : Type*} [TopologicalSpace T] {z : T → V Y} {v : T → Ray Y}
    (g : Witness Γ) (hz : Continuous z) (hv : Continuous v) : IsClosed {t | hit g (z t) (v t)} := by
  simp only [hit,ofPred_forall]
  exact isClosed_iInter fun _ =>
    isClosed_le (hz.dotProduct hv.fst) (hv.snd.mul (hz.dotProduct continuous_const))

theorem actual (cm : IsCompl (nullRows (pos (P := P))) M) (g : Witness Γ) (q : P) :
    ∃ v ∈ K g M, ∀ u, expect u (g.val (Γ q)) ≤ expect u (g.val (Γ u)) → hit g (pos u) v := by
  obtain ⟨v,hv,he⟩ := project cm (rows g (Γ q))
  simp only [eval] at he
  refine ⟨v,⟨hv,fun a _ => ?_⟩,fun u h b => ?_⟩
  · rw [eval,he]
    exact mul_le_mul_of_nonneg_left (weak_expect g.property a q) hv.2.2
  · rw [eval,he]
    exact mul_le_mul_of_nonneg_left (h.trans (weak_expect g.property _ _)) hv.2.2

/-- Exclude a common projective minimizer. The two distinguished points rule out
finite prices, while the entire rival cell rules out the equator. -/
theorem gap (cm : IsCompl (nullRows (pos (P := P))) M) (mid : Midpoints P)
    (ir : Irreversible (weakDrift Γ)) (p q : P) (ne : Γ p ≠ Γ q) (free : Free pos Γ (Γ q)) :
    ∃ g : Witness Γ, ∀ v ∈ K g M, hit g (pos p) v → (∀ a, Γ a = Γ q → hit g (pos a) v) → False := by
  obtain ⟨g,m,hg,hm⟩ := bend mid ir p q ne
  refine ⟨g,fun v hv hp hq => ?_⟩
  have posv : 0 < v.2 := by
    refine lt_of_le_of_ne hv.1.2.2 fun he => ?_
    have nonneg (b : P) : 0 ≤ pos b ⬝ᵥ v.1 := by
      simpa only [← he,zero_mul] using hv.2 b (mem_univ b)
    have vanish (b) (hb : Γ b = Γ q) : pos b ⬝ᵥ v.1 ≤ 0 := by
      simpa only [← he,zero_mul] using hq b hb q
    have z := Submodule.disjoint_def.mp cm.disjoint v.1 (free _ nonneg vanish) hv.1.2.1
    have vz : v = 0 := Prod.ext z he.symm
    simpa only [vz,Metric.mem_sphere,dist_self,zero_ne_one] using hv.1.1
  let f : Tests P := ⟨v.1,measurable_of_finite _,fun _ => Integrable.of_finite⟩
  have hh := hm f
  simp only [← atomDot] at hh
  have a := hp p
  have b := hq q rfl q
  have c := hv.2 m (mem_univ _)
  rw [eval] at a b c
  change pos p ⬝ᵥ v.1 + pos q ⬝ᵥ v.1 = 2 * (pos m ⬝ᵥ v.1) at hh
  linarith only [a,b,c,hh,mul_lt_mul_of_pos_left hg posv]

abbrev Space (Y : Type*) (n : ℕ) := V Y × (Fin n → V Y)

def patch (M : Submodule ℝ (V Y)) (n : ℕ) (g : Witness Γ) : Set (Space Y n) :=
  {z | ¬ ∃ v ∈ K g M, hit g z.1 v ∧ ∀ i, hit g (z.2 i) v}

omit [MeasurableSingletonClass Y] in
theorem patch_open (n : ℕ) (g : Witness Γ) : IsOpen (patch M n g) := by
  let : CompactSpace (K g M) := isCompact_iff_compactSpace.mp compact_upper
  let D := {t : Space Y n × K g M | hit g t.1.1 t.2.val ∧ ∀ i, hit g (t.1.2 i) t.2.val}
  have h : IsClosed D := by
    simp only [D,ofPred_and,ofPred_forall]
    exact (closed_hit g continuous_fst.fst continuous_snd.subtype_val).inter
      (isClosed_iInter fun i => closed_hit g ((continuous_apply i).comp continuous_fst.snd)
        continuous_snd.subtype_val)
  have he : patch M n g = (Prod.fst '' D)ᶜ := by
    ext z
    apply not_congr
    constructor
    · rintro ⟨v,hv,a⟩; exact ⟨(z,⟨v,hv⟩),a,rfl⟩
    · rintro ⟨⟨z,v⟩,h,rfl⟩; exact ⟨_,v.property,h⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ h).isOpen_compl

theorem finite_patch (cm : IsCompl (nullRows (pos (P := P))) M) (mid : Midpoints P)
    (ir : Irreversible (weakDrift Γ)) (p q : P) (ne : Γ p ≠ Γ q) (free : Free pos Γ (Γ q)) :
    ∃ (n : ℕ) (a : Fin n → P), (∀ i, Γ (a i) = Γ q) ∧
      ∃ g : Witness Γ, (pos p,fun i => pos (a i)) ∈ patch M n g := by
  obtain ⟨g,hg⟩ := gap cm mid ir p q ne free
  let D := {u | Γ u = Γ q}
  let A (a : D) := {v | hit g (pos a.val) v}
  let S := K g M ∩ {v | hit g (pos p) v}
  have ks : IsCompact S := compact_upper.inter_right (closed_hit _ continuous_const continuous_id)
  have no : ¬ ∀ s : Finset D, (S ∩ ⋂ a ∈ s, A a).Nonempty := by
    intro all
    obtain ⟨v,⟨hv,hp⟩,ha⟩ := ks.inter_iInter_nonempty A
      (fun _ => closed_hit _ continuous_const continuous_id) all
    exact hg v hv hp (fun a h => mem_iInter.mp ha ⟨a,h⟩)
  push Not at no
  obtain ⟨s,hs⟩ := no
  refine ⟨s.card,fun i => (s.equivFin.symm i).val.val,
    fun i => (s.equivFin.symm i).val.property,g,?_⟩
  rintro ⟨v,hv,hp,ha⟩
  apply not_nonempty_iff_eq_empty.mpr hs
  refine ⟨v,⟨hv,hp⟩,mem_iInter₂.mpr fun u hu => ?_⟩
  simpa only [A,mem_ofPred_eq,Equiv.symm_apply_apply] using ha (s.equivFin ⟨u,hu⟩)

theorem free_cover (mid : Midpoints P) (ir : Irreversible (weakDrift Γ)) :
    ∃ T : Set (Witness Γ), T.Countable ∧ ∀ e : Pair Γ, Free pos Γ (Γ e.val.2) →
      ∃ g ∈ T, 0 < weakDrift Γ e g.val := by
  obtain ⟨M,cm⟩ := (nullRows (pos (P := P))).exists_isCompl
  choose T ht he using fun n => isOpen_iUnion_countable _ (patch_open (M := M) (Γ := Γ) n)
  refine ⟨⋃ n, T n,countable_iUnion ht,fun e free => ?_⟩
  let p := e.val.1
  let q := e.val.2
  obtain ⟨n,a,ha,g,hg⟩ := finite_patch cm mid ir p q e.property free
  have inT : (pos p,fun i => pos (a i)) ∈ ⋃ g ∈ T n, patch M n g := by
    rw [he]; exact mem_iUnion.mpr ⟨g,hg⟩
  obtain ⟨f,hf,win⟩ := mem_iUnion₂.mp inT
  refine ⟨f,mem_iUnion.mpr ⟨n,hf⟩,?_⟩
  apply sub_pos.mpr
  by_contra! hn
  obtain ⟨v,hv,hit⟩ := actual cm f q
  exact win ⟨v,hv,hit p hn,fun i => hit (a i) (by rw [ha])⟩

theorem trapped_cover (few : (Trapped pos Γ).Countable) (ir : Irreversible (weakDrift Γ)) :
    ∃ T : Set (Witness Γ), T.Countable ∧ ∀ e : Pair Γ, ¬ Free pos Γ (Γ e.val.2) →
      ∃ g ∈ T, 0 < weakDrift Γ e g.val := by
  let U (r : R) (g : Witness Γ) (a : P) := {z : V Y | z ⬝ᵥ rows g (Γ a) < z ⬝ᵥ rows g r}
  let W (r : R) (g : Witness Γ) := ⋃ a, U r g a
  have op (r g) : IsOpen (W r g) := isOpen_iUnion fun a =>
    isOpen_lt (continuous_id.dotProduct continuous_const) (continuous_id.dotProduct continuous_const)
  choose T ht he using fun r => isOpen_iUnion_countable _ (op r)
  refine ⟨⋃ r ∈ Trapped pos Γ, T r,few.biUnion fun r _ => ht r,fun e hn => ?_⟩
  let r := Γ e.val.2
  let p := e.val.1
  obtain ⟨g,hg,h⟩ := expose e (ir e)
  have hit : pos p ∈ ⋃ f ∈ T r, W r f := by
    rw [he]
    refine mem_iUnion.mpr ⟨⟨g,hg⟩,mem_iUnion.mpr ⟨p,?_⟩⟩
    change pos p ⬝ᵥ rows ⟨g,hg⟩ (Γ p) < pos p ⬝ᵥ rows ⟨g,hg⟩ r
    rw [eval,eval]
    exact sub_pos.mp h
  obtain ⟨f,hf,hf'⟩ := mem_iUnion₂.mp hit
  obtain ⟨a,ha⟩ := mem_iUnion.mp hf'
  refine ⟨f,mem_iUnion₂.mpr ⟨r,⟨mem_range_self _,hn⟩,hf⟩,sub_pos.mpr ?_⟩
  change pos p ⬝ᵥ rows f (Γ a) < pos p ⬝ᵥ rows f r at ha
  rw [eval,eval] at ha
  exact (weak_expect f.property p a).trans_lt ha

/-- Coverage splits into transfers into trapped labels and all others. -/
theorem cover (few : (Trapped pos Γ).Countable) (mid : Midpoints P)
    (ir : Irreversible (weakDrift Γ)) : ∃ g : ℕ → Witness Γ, Covers g := by
  obtain ⟨T,ct,ht⟩ := free_cover mid ir
  obtain ⟨U,cu,hu⟩ := trapped_cover few ir
  let z : Witness Γ := ⟨0,by simp [weakDrift]⟩
  obtain ⟨g,hg⟩ := ((ct.union cu).insert z).exists_eq_range (insert_nonempty _ _)
  refine ⟨g,fun e => ?_⟩
  have : ∃ f ∈ insert z (T ∪ U), 0 < weakDrift Γ e f.val := by
    by_cases h : Free pos Γ (Γ e.val.2)
    · obtain ⟨f,hf,he⟩ := ht e h
      exact ⟨f,Or.inr (Or.inl hf),he⟩
    · obtain ⟨f,hf,he⟩ := hu e h
      exact ⟨f,Or.inr (Or.inr hf),he⟩
  rw [hg] at this
  obtain ⟨_,⟨n,rfl⟩,h⟩ := this
  exact ⟨n,h⟩

/-- Discard components of each row that vanish on the whole family. -/
theorem reduce (cm : IsCompl (nullRows (pos (P := P))) M) (g : Witness Γ) :
    ∃ f : Witness Γ, (∀ r, rows f r ∈ M) ∧ ∀ p r, expect p (f.val r) = expect p (g.val r) := by
  have ex (r : R) : ∃ u ∈ M, ∀ p : P, pos p ⬝ᵥ u = expect p (g.val r) := by
    have mem : rows g r ∈ nullRows (pos (P := P)) ⊔ M := by
      rw [cm.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨z,hz,u,hu,eq⟩ := Submodule.mem_sup.mp mem
    exact ⟨u,hu,fun p => by rw [← eval,← eq,dotProduct_add,hz p,zero_add]⟩
  choose u hu he using ex
  let f (r : R) : Tests P := ⟨u r,measurable_of_finite _,fun _ => Integrable.of_finite⟩
  have eq (p r) : expect p (f r) = expect p (g.val r) := (atomDot p (f r)).symm.trans (he r p)
  refine ⟨⟨f,fun e => ?_⟩,hu,eq⟩
  simp only [weakDrift,eq]
  exact g.property e

omit [MeasurableSingletonClass Y] in
/-- A family of rows with pointwise lower bounds on a countable sample and
upper bounds throughout a free cell is norm bounded modulo null rows. -/
theorem bounded {C : Set P} (hs : Sample pos Γ C) (cm : IsCompl (nullRows (pos (P := P))) M)
    {r : R} (free : Free pos Γ r) (f : ℕ → V Y) (sub : ∀ n, f n ∈ M)
    (low : ∀ a ∈ C, ∃ b : ℝ, ∀ n, b ≤ pos a ⬝ᵥ f n)
    (high : ∀ p, Γ p = r → ∃ d : ℝ, ∀ n, pos p ⬝ᵥ f n ≤ d) :
    ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B := by
  choose b hb using low
  choose d hd using high
  let S := cap M ∩ {v : Ray Y | (∀ a, ∀ ha : a ∈ C, v.2 * b a ha ≤ pos a ⬝ᵥ v.1) ∧
    (∀ p, ∀ hp : Γ p = r, pos p ⬝ᵥ v.1 ≤ v.2 * d p hp)}
  have ks : IsCompact S := by
    apply (compact_cap M).inter_right
    simp only [ofPred_and,ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le
        (continuous_snd.mul continuous_const) (continuous_const.dotProduct continuous_fst)
    · exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le
        (continuous_const.dotProduct continuous_fst) (continuous_snd.mul continuous_const)
  have posv (v) (hv : v ∈ S) : 0 < v.2 := by
    refine lt_of_le_of_ne hv.1.2.2 fun he => ?_
    have nonneg (a : P) : 0 ≤ pos a ⬝ᵥ v.1 := by
      refine test hs _ (fun b h => ?_) a
      simpa only [← he,zero_mul] using hv.2.1 b h
    have vanish (p) (hp : Γ p = r) : pos p ⬝ᵥ v.1 ≤ 0 := by
      simpa only [← he,zero_mul] using hv.2.2 p hp
    have z := Submodule.disjoint_def.mp cm.disjoint v.1 (free _ nonneg vanish) hv.1.2.1
    have vz : v = 0 := Prod.ext z he.symm
    simpa only [vz,Metric.mem_sphere,dist_self,zero_ne_one] using hv.1.1
  obtain ⟨ε,hε,he⟩ := ks.exists_forall_le' continuous_snd.continuousOn posv
  refine ⟨1/ε,fun n => ?_⟩
  let y : Ray Y := (f n,1)
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr (fun e => one_ne_zero (congrArg Prod.snd e : (1:ℝ) = 0))
  have mem : ‖y‖⁻¹ • y ∈ S := by
    refine ⟨⟨?_,M.smul_mem _ (sub n),?_⟩,fun a ha => ?_,fun p hp' => ?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_cancel₀ hp.ne']
    · change 0 ≤ ‖y‖⁻¹ * 1; positivity
    · change (‖y‖⁻¹ * 1) * _ ≤ pos a ⬝ᵥ (‖y‖⁻¹ • f n)
      rw [dotProduct_smul,smul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (hb a ha n) (inv_pos.mpr hp).le
    · change pos p ⬝ᵥ (‖y‖⁻¹ • f n) ≤ (‖y‖⁻¹ * 1) * _
      rw [dotProduct_smul,smul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (hd p hp' n) (inv_pos.mpr hp).le
  have h : ε ≤ ‖y‖⁻¹ * 1 := he _ mem
  rw [inv_mul_eq_div,le_div_iff₀ hp,mul_comm] at h
  exact le_trans (show ‖f n‖ ≤ ‖y‖ from by rw [Prod.norm_def]; exact le_max_left _ _)
    ((le_div_iff₀ hε).mpr h)

omit [MeasurableSingletonClass Y] in
theorem exp_norm (f : Tests P) (p : P) : ‖expect p f‖ ≤ ‖f.val‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := p.val.toMeasure) (f := f.val)
    (Eventually.of_forall (norm_le_pi_norm f.val))
  rw [probReal_univ,mul_one] at h
  exact h

/-- Damping the sampled and trapped rows suffices for *every* row. -/
theorem scaled (few : (Trapped pos Γ).Countable) (cm : IsCompl (nullRows (pos (P := P))) M)
    (g : ℕ → Witness Γ) (sub : ∀ n r, rows (g n) r ∈ M) : SigmaBounded (costs g) := by
  rcases isEmpty_or_nonempty P with empty | has
  · exact ⟨0,fun i => isEmptyElim i.1⟩
  obtain ⟨p₀⟩ := has
  obtain ⟨C,hC,hs⟩ := sample pos Γ
  let A := insert (Γ p₀) (Γ '' C ∪ Trapped pos Γ)
  have ct : A.Countable := ((hC.image _).union few).insert _
  let := ct.to_subtype
  let := (insert_nonempty (Γ p₀) (Γ '' C ∪ Trapped pos Γ)).to_subtype
  obtain ⟨w,hw,hsum⟩ := damp fun (r : A) n => ‖rows (g n) r.val‖
  let f (r : R) (n : ℕ) := w n • rows (g n) r
  have eq (r n) : ‖f r n‖ = w n * ‖rows (g n) r‖ := by
    rw [show f r n = w n • rows (g n) r from rfl,norm_smul,Real.norm_of_nonneg (hw n).le]
  have bA (r) (hr : r ∈ A) : ∃ B, ∀ n, ‖f r n‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hsum ⟨r,hr⟩).tendsto_atTop_zero.bddAbove_range
    exact ⟨B,fun n => (eq r n).trans_le (hB (mem_range_self n))⟩
  have comp (a b : P) (n) : pos a ⬝ᵥ f (Γ a) n ≤ pos a ⬝ᵥ f (Γ b) n := by
    simp only [f,dotProduct_smul,smul_eq_mul,eval]
    exact mul_le_mul_of_nonneg_left (weak_expect (g n).property a b) (hw n).le
  have norm (p : P) (r n) : |pos p ⬝ᵥ f r n| ≤ ‖f r n‖ := by
    rw [eq]
    simp only [f,dotProduct_smul,smul_eq_mul,eval,abs_mul,abs_of_pos (hw n)]
    exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact exp_norm _ _) (hw n).le
  have bR (r) (hr : r ∈ range Γ) : ∃ B, ∀ n, ‖f r n‖ ≤ B := by
    by_cases hf : Free pos Γ r
    · obtain ⟨a,rfl⟩ := hr
      apply bounded hs cm hf _ (fun n => M.smul_mem _ (sub n _))
      · intro b hb
        obtain ⟨B,hB⟩ := bA (Γ b) (Or.inr (Or.inl (mem_image_of_mem _ hb)))
        exact ⟨-B,fun n => (abs_le.mp ((norm b _ n).trans (hB n))).1.trans (comp b a n)⟩
      · intro b hb
        obtain ⟨B,hB⟩ := bA (Γ p₀) (Or.inl rfl)
        rw [← hb]
        exact ⟨B,fun n => (comp b p₀ n).trans (abs_le.mp ((norm b _ n).trans (hB n))).2⟩
    exact bA r (Or.inr (Or.inr ⟨hr,hf⟩))
  refine ⟨fun k n => k / w n,fun i => ?_⟩
  obtain ⟨B,hB⟩ := bR i.2.val i.2.property
  obtain ⟨k,hk⟩ := exists_nat_ge B
  refine ⟨k,fun n => (le_div_iff₀' (hw n)).mpr ?_⟩
  refine le_trans ?_ ((eq _ n).symm.trans_le ((hB n).trans hk))
  apply mul_le_mul_of_nonneg_left _ (hw n).le
  let v := (g n).val i.2.val
  change (∫ y, ‖v.val y‖ ∂i.1.val.toMeasure) ≤ ‖v.val‖
  have h := integral_mono (v.property.2 i.1).norm (integrable_const ‖v.val‖) (norm_le_pi_norm v.val)
  rwa [integral_const,probReal_univ,one_smul] at h

/-- Countable detection and assembly meet at exactly the same face condition. -/
theorem elicit (few : (Trapped pos Γ).Countable) (mid : Midpoints P) :
    Elicitable Γ ↔ Irreversible (weakDrift Γ) := by
  refine ⟨fun h => h.irreversible,fun ir => ?_⟩
  obtain ⟨g,hg⟩ := cover few mid ir
  obtain ⟨M,cm⟩ := (nullRows (pos (P := P))).exists_isCompl
  choose f sub eq using fun n => reduce cm (g n)
  have hf : Covers f := by
    intro e
    obtain ⟨n,h⟩ := hg e
    exact ⟨n,by simp only [weakDrift,eq]; exact h⟩
  exact hf.elicit (scaled few cm f sub)

theorem countable_iff (few : (Trapped pos Γ).Countable) (mid : Midpoints P) :
    Elicitable Γ ↔ AllCountable Γ := (elicit few mid).trans (detection _ few).symm

end Faces
end Universal
