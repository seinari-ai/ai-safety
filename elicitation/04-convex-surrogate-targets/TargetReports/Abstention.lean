import TargetReports.Geometry

/-! # A global obstruction for multiclass rejection

Place a chord through the uniform law. At least one endpoint has a mass ≥ 2/n;
the opposite endpoint cannot agree on the winning label. We need strict
inequality in the cost, so we may stop both rays before a support change.
A second obstruction uses three classes and the continuity of the order on
a scalar report line. -/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Targets.Reject

variable {X Y E : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {τ : ℝ}

def score (τ : ℝ) (p : Vector Y) : Option Y → ℝ
  | none => τ
  | some i => p i

def goal (τ : ℝ) (p : Law Y) := winners (score τ p.val)

theorem free (hτ : 1 ≤ τ) : Exact obs (goal (Y := Y) τ) 0 := by
  refine ⟨zero none (fun p a => ?_),fun _ _ => Nat.zero_le _⟩
  cases a with
  | none => exact le_rfl
  | some i =>
    exact (single_le_sum (f := p.val) (fun j _ => p.property.1 j) (mem_univ i)).trans
      (p.property.2.trans_le hτ)

variable [Nonempty Y]

theorem upper (τ : ℝ) : BothVia obs (goal (Y := Y) τ) (Coord (Fintype.card Y - 1)) := by
  refine full_upper (score τ) (fun a => ?_)
  cases a
  · exact continuous_const
  · exact continuous_apply _

omit [Nonempty Y] in
theorem separation {x : Vector Y} (hx : x ≠ 0) (hz : ∑ i, x i = 0) {a t : ℝ} (ht : 0 < t)
    (i : Y) (hi : τ < a + t * |x i|) :
    Disjoint (winners (score τ ((fun _ => a) + t • x)))
      (winners (score τ ((fun _ => a) - t • x))) := by
  refine Set.disjoint_left.mpr fun b hb hc => ?_
  cases b with
  | none =>
    have h : a + t * x i ≤ τ := hb (some i)
    have h' : a - t * x i ≤ τ := hc (some i)
    rcases le_total 0 (x i) with hl|hl
    · rw [abs_of_nonneg hl] at hi; exact hi.not_ge h
    · rw [abs_of_nonpos hl] at hi; linarith
  | some j =>
    have hu (k : Y) : x k = x j := by
      have hp : a + t * x k ≤ a + t * x j := hb (some k)
      have hn : a - t * x k ≤ a - t * x j := hc (some k)
      exact mul_left_cancel₀ ht.ne' (show t * x k = t * x j by linarith)
    let _ : Nonempty Y := ⟨j⟩
    simp_rw [hu,sum_const,card_univ,nsmul_eq_mul] at hz
    exact hx (funext fun k => (hu k).trans ((mul_eq_zero.mp hz).resolve_left (by positivity)))

/-- High rejection prices force n−1 coordinates even when rejection wins at
uniform. The critical comparison is with `2/n`, rather than `1/n`. -/
theorem expensive (hτ : τ * Fintype.card Y < 2) :
    Exact obs (goal (Y := Y) τ) (Fintype.card Y - 1) := by
  let n : ℝ := Fintype.card Y
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let a := 1/n
  have ha : 0 < a := by unfold a; positivity
  have hτ' : τ/2 < a := (lt_div_iff₀ hn).mpr (by change τ*n < 2 at hτ; linarith)
  obtain ⟨b,hb,ha'⟩ := exists_between (max_lt ha hτ')
  obtain ⟨hb₀,hb'⟩ := max_lt_iff.mp hb
  have ht : ∑ _i : Y, a = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]; change n*(1/n) = 1; field_simp
  refine ⟨upper τ,fun k h => ?_⟩
  rw [← dim_coord k]
  apply full_lower (G := fun p => winners (score τ p)) (fun _ => ha) ht _ h
  intro x hx hz
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => |x j|) univ_nonempty
  have hp : 0 < |x i| := lt_of_not_ge fun hle => hx (funext fun j => abs_nonpos_iff.mp
    ((hi j (mem_univ j)).trans hle))
  let t := b / |x i|
  have ht' := div_pos hb₀ hp
  have he : t * |x i| = b := div_mul_cancel₀ _ hp.ne'
  have hl (j) : |t * x j| < a := by
    rw [abs_mul,abs_of_pos ht']
    exact (mul_le_mul_of_nonneg_left (hi j (mem_univ _)) ht'.le).trans_lt (he.trans_lt ha')
  refine ⟨t,t,ht',ht',fun j => ?_,fun j => ?_,separation hx hz ht' i (by linarith)⟩
  · change 0 < a + t*x j; linarith [(abs_lt.mp (hl j)).1]
  · change 0 < a - t*x j; linarith [(abs_lt.mp (hl j)).2]

omit [Nonempty Y] in
/-- Restrict to any face. A correct nonrejecting decision stays inside the
face because a probability vector has a strictly positive coordinate. -/
theorem face (e : X ↪ Y) (h : Via obs (goal (Y := Y) τ) E) : Via obs (goal (Y := X) τ) E := by
  let K (x : X) : Vector Y := Pi.single (e x) 1
  let q (p : Law X) (y : Y) := ∑ x, p.val x * K x y
  have hk (x : X) (y : Y) : 0 ≤ K x y := by simp [K,Pi.single_apply]; split <;> norm_num
  have hq (p : Law X) (y : Y) : 0 ≤ q p y :=
    sum_nonneg fun x _ => mul_nonneg (p.property.1 _) (hk _ _)
  have hm (p : Law X) : ∑ y, q p y = 1 := by
    unfold q; rw [sum_comm]; simp [K,Pi.single_apply,p.property.2]
  let g (p : Law X) : Law Y := ⟨q p,hq p,hm p⟩
  let f : Option Y → Option X := fun a => a.bind fun y =>
    if hy : ∃ i, e i = y then some hy.choose else none
  have he (p : Law X) (i : X) : q p (e i) = p.val i := by
    simp [q,K,Pi.single_apply,e.injective.eq_iff]
  have hf (p : Law X) (a : Option Y) (ha : a ∈ goal τ (g p)) : f a ∈ goal τ p := by
    have eq (b : Option X) : score τ p.val b = score τ (q p) (b.map e) := by
      cases b with
      | none => rfl
      | some i => exact (he _ _).symm
    have hh : score τ (q p) a = score τ p.val (f a) := by
      cases a with
      | none => rfl
      | some y =>
        have hy : ∃ i, e i = y := by
          by_contra! hn
          have hz : q p y = 0 := sum_eq_zero fun i _ => by simp [K,Ne.symm (hn i)]
          have hl (i : X) : p.val i ≤ 0 := (he p i).symm.trans_le
            ((show q p (e i) ≤ q p y from ha (some (e i))).trans_eq hz)
          have hv := sum_nonpos (s := univ) fun i _ => hl i
          linarith [p.property.2]
        simp only [f,Option.bind_some,dif_pos hy,score]
        exact (congrArg (q p) hy.choose_spec.symm).trans (he p _)
    exact fun b => (eq b).trans_le ((ha _).trans_eq hh)
  have hv := (h.restrict g).channel (Q := obs) K hk (fun _ _ => rfl)
  obtain ⟨S,L,ψ,hL,hv⟩ := hv
  refine ⟨S,L,f ∘ ψ,hL,?_⟩
  rcases hv with hu|hu
  · exact Or.inl fun p => ⟨(hu p).1,fun u h => hf p _ ((hu p).2 u h)⟩
  right; intro p
  obtain ⟨hb,w,δ,hd,hg⟩ := hu p
  exact ⟨hb,w,δ,hd,fun u hn => hg u (fun hu => hn (hf p _ hu))⟩

omit [Nonempty Y] in
theorem lower [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m) (hn : m ≤ Fintype.card Y)
    (hτ : τ * m < 2) (h : Via obs (goal (Y := Y) τ) E) : m - 1 ≤ finrank ℝ E := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card Y by simpa)
  simpa using (expensive (Y := Fin m) (τ := τ) (by simpa)).le (face e h)

end ConvexReports.Targets.Reject
