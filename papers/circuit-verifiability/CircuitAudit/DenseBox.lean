import CircuitAudit.Dense
import CircuitAudit.Bounded

/-! On a clean live path, recovering the dense gap field still costs every
 dimension even for a bounded promise problem. The two opposite corners
 control both totals, and hence both offsets at any off-flat observation. -/
namespace CircuitAudit.Dense
open Finset Module Network
noncomputable section
variable {k p q : ℕ}

abbrev boosted (k : ℕ) : Net (k+k) (k+1) (k+1) :=
  { net k with mixA := fun s => if s then 2 else -2, mixB := fun s => if s then -2 else 2 }
abbrev D (k : ℕ) : Gated.DefectFamily (C k) := (boosted k).defects 0 0
abbrev File (k : ℕ) := Gated.File (C k)
abbrev Tree (k : ℕ) := Gated.Plan (C k)

def Robust (V : Tree k p q) := ∀ z, Keys.Bounded z →
  ((D k).Safe z → V.run z) ∧ ((∃ x, 1 ≤ (D k).score z x) → ¬ V.run z)

def delta (w : (C k).W) (x : X k) := (C k).a x w - (C k).b x w

theorem gap_eq (s : Bool) (w : (C k).W) (x : X k) :
    ((D k).branch s).gap x w = Gated.signed s (2 * delta w x) := by
  change (if s then (2:ℝ) else -2) * (C k).a x w + (if s then -2 else 2) * (C k).b x w = _
  cases s <;> simp [Gated.signed,delta] <;> ring

/-- The box obstruction picks out the same proper nuisance flat as the
 unbounded synthesis test. The gain change preserves each branch kernel. -/
theorem empty_flat (s : Bool) (z : X k) : z ∈ ((D k).branch s).closure ∅ ↔ z.1 = false := by
  have e : ((D k).branch s).K = (A k s).K := by
    ext w
    rw [DefectFamily.mem_K,DefectFamily.mem_K]
    apply forall_congr'
    intro x
    rw [gap_eq,equal]; cases s <;> simp [Gated.signed,delta,sub_eq_zero]
  simp only [DefectFamily.closure,mem_filter,mem_univ,true_and,e]
  rw [(C k).hidden_empty,inf_top_eq]
  constructor
  · intro le
    let u : V k := Pi.single 0 1
    have h := ((C k).mem_hidden.mp (le ((kernel k s (u,u)).mpr (by simp [u]))) z (mem_singleton_self _)).1
    change row (features k (Fin.castAdd k)) z u = 0 at h
    simpa [reading,u,bit] using h
  · intro hz w hw
    obtain ⟨_,ha,hb⟩ := (kernel k s w).mp hw
    apply (C k).mem_hidden.mpr
    intro x hx
    obtain rfl := mem_singleton.mp hx
    change row (features k (Fin.castAdd k)) x w.1 = 0 ∧ row (features k (Fin.natAdd k)) x w.2 = 0
    simp [reading,hz,ha,hb,bit]

abbrev zeros (k : ℕ) := fun _ : Fin k => false

theorem split_point (z : X k) : ∃ b x y, z = point k b x y := by
  refine ⟨z.1,fun i => z.2 (Fin.castAdd k i),fun i => z.2 (Fin.natAdd k i),?_⟩
  simp only [point,Fin.append_castAdd_natAdd]

def value (u : V k) (x : Fin k → Bool) := ∑ i, (1 + bit (x i)) * u i.succ

@[simp] theorem value_zero (u : V k) : value u (zeros k) = total k u := by
  simp [value,zeros,bit,total]

private theorem value_all (u : V k) : value u (fun _ => true) = 2 * total k u := by
  simp [value,bit,total,mul_sum,one_add_one_eq_two]

theorem delta_point (w : (C k).W) (b : Bool) (x y : Fin k → Bool) :
    delta w (point k b x y) = bit b * w.1 0 + value w.1 x - (bit b * w.2 0 + value w.2 y) := by
  rw [delta,left,right]; rfl

private theorem interior (w : (C k).W) (small : ∀ x, |delta w x| < 1)
    (pin : w.1 0 = 0 ∨ ∃ z : X k, z.1 = true ∧ (C k).a z w = 0 ∧ (C k).b z w = 0) :
    (∀ i, |w.1 i| < 2) ∧ ∀ i, |w.2 i| < 2 := by
  have h (x y : Fin k → Bool) := abs_lt.mp (small (point k false x y))
  simp only [delta_point,show bit false = 0 from rfl,zero_mul,zero_add] at h
  have a := h (zeros k) (fun _ => true)
  have b := h (fun _ => true) (zeros k)
  have c := h (zeros k) (zeros k)
  simp only [value_zero,value_all] at a b c
  have z : |w.1 0| < 2 ∧ |w.2 0| < 2 := by
    rcases pin with e | ⟨z,hz,ha,hb⟩
    · have t := abs_lt.mp (small (point k true (zeros k) (zeros k)))
      simp only [delta_point,value_zero,show bit true = 1 from rfl,one_mul] at t
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
    obtain ⟨s,x,y,rfl⟩ := split_point z
    change s = true at hz
    subst s
    rw [left] at ha; rw [right] at hb
    change 1 * w.1 0 + value w.1 x = 0 at ha
    change 1 * w.2 0 + value w.2 y = 0 at hb
    have d := h x (zeros k)
    have e := h (zeros k) y
    rw [value_zero] at d e
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  constructor
  · refine Fin.forall_fin_succ.mpr ⟨z.1,fun i => ?_⟩
    have d := h (unit k i) (zeros k)
    rw [value_zero, value, single] at d
    rw [abs_lt]; constructor <;> linarith
  · refine Fin.forall_fin_succ.mpr ⟨z.2,fun i => ?_⟩
    have d := h (zeros k) (unit k i)
    rw [value_zero, value, single] at d
    rw [abs_lt]; constructor <;> linarith

private theorem injective_path (V : Tree k p q) (ok : Robust V) (P : Submodule ℝ (C k).W)
    (sub : P ≤ (V.slice 1).free 0)
    (pin : (∀ w ∈ P, w.1 0 = 0) ∨ ∃ z ∈ V.seen (1,0), z.1 = true) : P = ⊥ := by
  by_contra ne
  obtain ⟨u,hu,un⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let f := Sum.elim u.1 u.2
  obtain ⟨j,hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra! h
    exact un (Prod.ext (funext fun i => h (.inl i)) (funext fun i => h (.inr i)))
  obtain ⟨t,ht,i,hit⟩ := Keys.scale_box f j hj
  let w := t • u
  have hw : w ∈ P := P.smul_mem _ hu
  have box : Keys.Box w.1 ∧ Keys.Box w.2 := ⟨fun j => ht (.inl j),fun j => ht (.inr j)⟩
  have live : 0 < Gated.signed true 1 := zero_lt_one
  have clean := (ok (1,0) (by simp [Keys.Bounded,Keys.Box])).1
    (((D k).safe_iff live _).mpr (DefectFamily.safe_zero _))
  have same (v) (hv : v ∈ P) : V.Same (1,0) (1,v) := by
    apply (V.same_slice ..).mpr
    simpa only [zero_add] using ((V.slice 1).same_iff 0 v).mpr (sub hv)
  have upper (v) (hv : v ∈ P) (b : Keys.Box v.1 ∧ Keys.Box v.2) (x : X k) : delta v x < 1 := by
    by_contra! ge
    apply (ok (1,v) ⟨le_of_eq (abs_of_pos zero_lt_one),b⟩).2 ⟨x,?_⟩
      ((Gated.Plan.same_run (same v hv)).mpr clean)
    rw [Gated.DefectFamily.live_score _ live,DefectFamily.score,gap_eq]
    change 1 ≤ min (1:ℝ) (max (2 * delta v x - 1) 0)
    exact le_min le_rfl ((show 1 ≤ 2 * delta v x - 1 by linarith).trans (le_max_left ..))
  have small (x : X k) : |delta w x| < 1 := by
    have neg := upper (-w) (P.neg_mem hw) (by simpa [Keys.Box] using box) x
    have e : delta (-w) x = -delta w x := by simp [delta]; ring
    rw [e] at neg
    exact abs_lt.mpr ⟨by linarith,upper w hw box x⟩
  have inner := interior w small (by
    rcases pin with h | ⟨z,hz,e⟩
    · exact Or.inl (h w hw)
    have eq := Gated.Plan.same_trace (same w hw) hz
    simp only [Gated.trace,CircuitClass.trace,Prod.mk.injEq,map_zero] at eq
    exact Or.inr ⟨z,e,eq.2⟩)
  have low : |t * f i| < 2 := by cases i with
    | inl j => exact inner.1 j
    | inr j => exact inner.2 j
  rw [hit] at low; norm_num at low

private theorem path_cost (V : Tree k p q) : loss ⊤ ((V.slice 1).free 0) ≤ 2*p+q := by
  obtain ⟨hc,hl,hb⟩ := (V.slice 1).budget 0
  rw [← inf_eq_right.mpr hl,loss_chain,top_inf_eq,CircuitClass.trace_rank]
  have := (rowRank (C k).a).card_bound ((V.slice 1).seen 0)
  have := (rowRank (C k).b).card_bound ((V.slice 1).seen 0)
  omega

private theorem all_cost : loss ⊤ (⊥ : Submodule ℝ (C k).W) = (k+1)+(k+1) := by
  rw [loss_top]; change finrank ℝ (V k × V k) - _ = _
  simp [dim,finrank_prod,V]

/-- Adaptive real probes can mix both banks and the bias. -/
theorem box_lower (V : Tree k p q) (ok : Robust V) : 2*k+1 ≤ 2*p+q := by
  let f : Row (C k).W := (LinearMap.proj 0).comp (LinearMap.fst ..)
  have e := injective_path V ok ((V.slice 1).free 0 ⊓ f.ker) inf_le_left
    (Or.inl (fun _ h => LinearMap.mem_ker.mp h.2))
  have h := loss_chain ⊤ ((V.slice 1).free 0) f.ker
  rw [e,all_cost,top_inf_eq] at h
  have := path_cost V
  have := row_cost ((V.slice 1).free 0) f
  omega

/-- Even a single off-flat observation consumes the last free dimension. -/
theorem box_flat (V : Tree k p q) (ok : Robust V) (tight : 2*p+q = 2*k+1) :
    ∀ x ∈ V.seen (1,0), x.1 = false := by
  intro x hx
  by_contra! e
  have eq := injective_path V ok _ le_rfl (Or.inr ⟨x,hx,Bool.eq_true_of_not_eq_false e⟩)
  have h := path_cost V
  rw [eq,all_cost] at h
  omega
end
end CircuitAudit.Dense
