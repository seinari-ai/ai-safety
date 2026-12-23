import Sequential.Forest

/-!
# Two feedback channels with overlap

Left observes (x,z), right observes (y,z), and a blank channel is available.
Policy values are 0, the entries of x+y, and the entries of z. No channel
sees x and y together. The two message widths cannot be shared post hoc.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Overlap

abbrev State (n : ℕ) := (Coord n × Coord n) × Coord n
abbrev Pair (n : ℕ) := Bool × Fin n
abbrev Action (n : ℕ) := Option (Pair n)
abbrev Query := Option Bool

variable {n : ℕ} {ss : List (Slot Query)}

def x (n : ℕ) : State n →ₗ[ℝ] Coord n :=
  (LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)

def y (n : ℕ) : State n →ₗ[ℝ] Coord n :=
  (LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)

def z (n : ℕ) : State n →ₗ[ℝ] Coord n := LinearMap.snd ℝ _ _

def pair (f g : State n →ₗ[ℝ] Coord n) : State n →ₗ[ℝ] Vector (Pair n) :=
  LinearMap.pi fun i => (LinearMap.proj i.2).comp (if i.1 then g else f)

def channel (n : ℕ) : Query → State n →ₗ[ℝ] Vector (Pair n)
  | none => 0
  | some b => pair (if b then y n else x n) (z n)

def data (n : ℕ) [NeZero n] := binary (channel n)

def gaps (n : ℕ) := pair (x n + y n) (z n)

def W (n : ℕ) : Scores (State n) (Action n) := Tower.score (gaps n)

theorem gap_apply (v : State n) (b : Bool) (i : Fin n) :
    gaps n v (b,i) = if b then v.2 i else v.1.1 i + v.1.2 i := by
  cases b <;> rfl

theorem tied (v : State n) : Rewards.tied (W n) v ↔ gaps n v = 0 := Tower.tied v

theorem tie_coords (u v w : Coord n) : Rewards.tied (W n) ((u,v),w) ↔
    w = 0 ∧ u + v = 0 := by
  rw [tied]
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (true,i),funext fun i => congrFun h (false,i)⟩
  · rintro ⟨rfl,h⟩
    ext ⟨b,i⟩
    cases b
    · exact congrFun h i
    · rfl

theorem rank_eq (n : ℕ) : rank (W n) none = 2*n := by
  have hs : Function.Surjective (gaps n) := by
    intro t
    refine ⟨((fun i => t (false,i),0),fun i => t (true,i)),?_⟩
    ext ⟨b,i⟩
    simp only [gap_apply]; cases b <;> simp
  rw [rank_from_kernel none _ tied,LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi]
  simp [Pair]

variable [NeZero n]

theorem blank (n : ℕ) [NeZero n] : (data n).gain none = 0 := by
  apply LinearMap.ext
  intro v
  change Feedback.tilt _ (channel n none v) = _
  simp [channel]

theorem left (u v w v' : Coord n) : (data n).gain (some false) ((u,v),w) =
    (data n).gain (some false) ((u,v'),w) := by
  apply congrArg (Feedback.tilt _)
  ext ⟨b,i⟩; cases b <;> rfl

theorem right (u v w u' : Coord n) : (data n).gain (some true) ((u,v),w) =
    (data n).gain (some true) ((u',v),w) := by
  apply congrArg (Feedback.tilt _)
  ext ⟨b,i⟩; cases b <;> rfl

/-- On z = 0, removing the right private signal preserves a zero tape.
Each probe either reads the same input or becomes zero. -/
theorem cut {F : State n →ₗ[ℝ] Coord (total ss)} (h : Reads (data n) ss F)
    {u v : Coord n} (hf : F ((u,v),0) = 0) : F ((u,0),0) = 0 := by
  induction h with
  | nil => rfl
  | @step s ss q hq B F _ ih =>
    obtain ⟨hl,hr⟩ := (pack_zero _ _ _).mp hf
    refine (pack_zero _ _ _).mpr ⟨?_,ih hr⟩
    rcases q with _ | (_|_)
    · simp [blank]
    · rw [LinearMap.comp_apply,left u 0 0 v]; exact hl
    · have hz : (data n).gain (some true) ((u,0),0) = 0 := by
        rw [right u 0 0 0]; exact map_zero _
      simp [hz]

/-- Exact optimality forces the full 3n-dimensional signal to be retained. -/
theorem exact_lower (h : Resolves (data n) ss (W n)) : 3*n ≤ total ss := by
  obtain ⟨F,hF,he⟩ := h
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨u,v⟩,w⟩ hf
    obtain ⟨rfl,hs⟩ := (tie_coords _ _ _).mp (he _ hf)
    have hu := ((tie_coords _ _ _).mp (he _ (cut hF hf))).2
    rw [add_zero] at hu
    rw [hu,zero_add] at hs
    rw [hu,hs]; rfl
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp only [State,finrank_prod,dim_coord] at hd
  omega

private theorem head_blind {q : Query} {d : ℕ}
    (B : Vector (Pair n × Bool) →ₗ[ℝ] Coord d)
    (hb : ∀ v, Rewards.tied (W n) v → B ((data n).gain q v) = 0) (u v : Coord n) :
    B ((data n).gain q ((u,v),0)) = 0 := by
  rcases q with _ | (_|_)
  · simp [blank]
  · rw [left u v 0 (-u)]
    exact hb ((u,-u),0) ((tie_coords _ _ _).mpr ⟨rfl,add_neg_cancel _⟩)
  · rw [right u v 0 (-v)]
    exact hb ((-v,v),0) ((tie_coords _ _ _).mpr ⟨rfl,neg_add_cancel _⟩)

/-- If total width is the gap rank then the first observation ignores both
private signals. All 2n private coordinates must still fit in the tail. -/
theorem tail_lower {s : Slot Query} {p : Plan (data n).law (Action n) (s::ss)}
    (hp : p.uniform (W n)) (hd : total (s::ss) ≤ 2*n) : 2*n ≤ total ss := by
  obtain ⟨q,hq,B,hB⟩ := hp.first
  have hh := hB.saturated none hq (hd.trans_eq (rank_eq n).symm)
  obtain ⟨G,hG,he⟩ := hB (1/2) (by norm_num)
  let L := pack (B.comp ((data n).gain q)) G
  have hl : Reads (data n) (s::ss) L := .step hq B hG
  have hm (v : Ball (State n)) (hv : L v.val = 0) :=
    he v ((pack_zero _ _ _).mp hv).1 ((pack_zero _ _ _).mp hv).2
  let J : Coord n × Coord n →ₗ[ℝ] State n := LinearMap.inl ℝ _ _
  have hi : Function.Injective (G.comp J) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u,v⟩ hz
    have hz' : L ((u,v),0) = 0 := (pack_zero _ _ _).mpr ⟨head_blind B hh u v,hz⟩
    have hu : ((u,0),0) = (0 : State n) := by
      refine Tower.small (D := gaps n) L hm (cut hl hz') ?_
      simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      simpa [gap_apply] using norm_le_pi_norm (gaps n ((u,0),0)) (false,i)
    have heq : u = 0 := (Prod.mk_eq_zero.mp (Prod.mk_eq_zero.mp hu).1).1
    subst u
    have hv : ((0,v),0) = (0 : State n) := by
      refine Tower.small (D := gaps n) L hm hz' ?_
      simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      simpa [gap_apply] using norm_le_pi_norm (gaps n ((0,v),0)) (false,i)
    exact (Prod.mk_eq_zero.mp hv).1
  have hd' := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,dim_coord,dim_coord] at hd'
  omega

/-- Arbitrary order, width, menus and depth, including zero-width slots. -/
theorem uniform_lower (hn : 0 < n) {p : Plan (data n).law (Action n) ss}
    (hp : p.uniform (W n)) : 2*n+1 ≤ total ss := by
  induction ss with
  | nil =>
    have h := hp.approaches.rank_le none
    rw [rank_eq,total_nil] at h
    omega
  | cons s ss ih =>
    by_cases hz : s.width = 0
    · obtain ⟨k,hk⟩ := hp.drop_zero hz
      simpa [hz] using ih hk
    by_contra! hd
    have ht := tail_lower hp (Nat.le_of_lt_succ hd)
    rw [total_cons] at hd
    omega

end Sequential.Overlap
