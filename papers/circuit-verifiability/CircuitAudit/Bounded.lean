import CircuitAudit.Adaptivity

/-! Bounded real files. Even an exact dense first measurement can be erased
 on an entire box of one polarity. All subsequent measurements stay adaptive. -/
namespace CircuitAudit.Keys
open Finset Module Network
noncomputable section
variable {n p q : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Banks (n : ℕ) := Vec n × Vec n

def Box (u : Vec n) := ∀ i, |u i| ≤ 2

def Bounded (z : ℝ × Banks n) := |z.1| ≤ 1 ∧ Box z.2.1 ∧ Box z.2.2

/-- The gap between the two required verdicts is a whole unit of output. -/
def Robust (J : Finset (Fin n)) (V : Gated.Plan (arch J 0 0) p q) :=
  ∀ z, Bounded z → ((family J 0 0).Safe z → V.run z) ∧
    ((∃ x, 1 ≤ (family J 0 0).score z x) → ¬ V.run z)

private theorem extremum (f : Row (Vec n)) : ∃ y, Box y ∧ ∀ u, Box u → |f u| ≤ |f y| := by
  let e := fun i => (Pi.single i 1 : Vec n)
  have expand (u : Vec n) : f u = ∑ i, u i * f (e i) := by
    have eq : (∑ i, u i • e i) = u := by
      ext j; simp [sum_apply,e,Pi.single_apply,mul_ite]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f eq.symm
  let y := fun i => if 0 ≤ f (e i) then (2 : ℝ) else -2
  refine ⟨y,fun i => by unfold y; split <;> norm_num,fun u hu => ?_⟩
  rw [expand,expand]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (le_abs_self _)
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)).trans
  unfold y
  split
  next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_nonpos (le_of_not_ge h),mul_neg,neg_mul]

private theorem cancel_row (f g : Row (Vec n)) (y : Vec n) (hy : Box y)
    (h : ∀ u, Box u → |f u| ≤ |g y|) :
    ∃ L : Vec n →ₗ[ℝ] Vec n, ∀ u, Box u → Box (L u) ∧ f u + g (L u) = 0 := by
  by_cases e : g y = 0
  · refine ⟨0,fun u hu => ?_⟩
    have a := h u hu
    rw [e,abs_zero,abs_nonpos_iff] at a
    simp [Box,a]
  let L := ((-(g y)⁻¹) • f).smulRight y
  refine ⟨L,fun u hu => ?_⟩
  have eq : L u = (-(f u / g y)) • y := by
    simp [L,div_eq_mul_inv,mul_comm]
  rw [eq]
  constructor
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_div]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (abs_pos.mpr e)).mpr (h u hu))).trans (hy i)
  · rw [map_smul,smul_eq_mul,neg_mul,div_mul_cancel₀ _ e,add_neg_cancel]

structure Slice (n : ℕ) where
  s : Bool
  G : Vec n →ₗ[ℝ] Banks n
  active : ∀ u, coeff s (G u) = u
  bound : ∀ u, Box u → Box (G u).1 ∧ Box (G u).2

/-- The bank with larger support function can conceal the smaller one. -/
theorem erase_first (f : Row (Banks n)) : ∃ D : Slice n, ∀ u, Box u → f (D.G u) = 0 := by
  let a := f.comp (LinearMap.inl ..)
  let b := f.comp (LinearMap.inr ..)
  obtain ⟨x,hx,ha⟩ := extremum a
  obtain ⟨y,hy,hb⟩ := extremum b
  have eq (u v : Vec n) : f (u,v) = a u + b v := by
    change f (u,v) = f (u,0) + f (0,v)
    rw [← map_add]; simp
  rcases le_total |a x| |b y| with le | le
  · obtain ⟨L,hL⟩ := cancel_row a b y hy (fun u hu => (ha u hu).trans le)
    refine ⟨⟨true,LinearMap.id.prod L,fun _ => rfl,fun u hu => ⟨hu,(hL u hu).1⟩⟩,fun u hu => ?_⟩
    exact (eq u (L u)).trans (hL u hu).2
  · obtain ⟨L,hL⟩ := cancel_row b a x hx (fun u hu => (hb u hu).trans le)
    refine ⟨⟨false,L.prod LinearMap.id,fun _ => rfl,fun u hu => ⟨(hL u hu).1,hu⟩⟩,fun u hu => ?_⟩
    exact (eq (L u) u).trans ((add_comm ..).trans (hL u hu).2)

variable (J : Finset (Fin n))

theorem scale_box {ι : Type} [Fintype ι] (u : ι → ℝ) (j : ι) (hj : u j ≠ 0) :
    ∃ t : ℝ, (∀ i, |t * u i| ≤ 2) ∧ ∃ i, t * u i = 2 := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun k => |u k|) ⟨j,mem_univ _⟩
  have nz := (abs_pos.mp ((abs_pos.mpr hj).trans_le (hi j (mem_univ _))))
  refine ⟨2/u i,fun k => ?_,i,div_mul_cancel₀ _ nz⟩
  rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (mul_le_mul_of_nonneg_left (hi k (mem_univ _)) (by positivity)).trans
    (div_mul_cancel₀ _ (abs_ne_zero.mpr nz)).le

private theorem normalize (P : Submodule ℝ (Vec n)) (h : loss ⊤ P < n) :
    ∃ u ∈ P, Box u ∧ ∃ i, u i = 2 := by
  have hn : P ≠ ⊥ := by
    intro e
    simp [e,loss_top,dim] at h
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by by_contra! e; exact ne (funext e)
  obtain ⟨t,ht,i,hi⟩ := scale_box u j hj
  exact ⟨t • u,P.smul_mem t hu,ht,i,hi⟩

abbrev Wire (J : Finset (Fin n)) (s : Bool) (x : Bits n) := (mode J 0 0 s).gap x

theorem trace_wire (z : Gated.File (arch J 0 0)) (x : Bits n) :
    Gated.trace z x = (z.1,Wire J true x z.2,Wire J false x z.2) := by
  change (_, (arch J 0 0).a x z.2,(arch J 0 0).b x z.2) = (z.1,
    1 * (arch J 0 0).a x z.2 + 0 * (arch J 0 0).b x z.2,
    0 * (arch J 0 0).a x z.2 + 1 * (arch J 0 0).b x z.2)
  simp

def Thin (D : Slice n) := ∀ x, ∃ s, ∀ u, Wire J s x (D.G u) = 0

def pure (n : ℕ) (s : Bool) : Slice n :=
  if s then ⟨true,LinearMap.inl ..,fun _ => rfl,fun _ hu => ⟨hu,by simp [Box]⟩⟩
  else ⟨false,LinearMap.inr ..,fun _ => rfl,fun _ hu => ⟨by simp [Box],hu⟩⟩

private theorem silent (s : Bool) (x : Bits n) (u : Vec n) : Wire J (!s) x ((pure n s).G u) = 0 := by
  by_cases h : x ∈ sites J (!s)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [Wire,at_key]; cases s <;> rfl
  exact zero_off _ _ _ _ _ h

private theorem thin_disjoint (e : J = ∅) (D : Slice n) : Thin J D := by
  intro x
  have h : x ∉ sites J true ∩ sites J false := by rw [common,e]; simp
  rw [mem_inter,not_and_or] at h
  rcases h with h|h
  · exact ⟨true,fun _ => zero_off _ _ _ _ _ h⟩
  · exact ⟨false,fun _ => zero_off _ _ _ _ _ h⟩

abbrev center (J : Finset (Fin n)) (D : Slice n) := clean J 0 D.s
abbrev move (J : Finset (Fin n)) (D : Slice n) (u : Vec n) : Gated.File (arch J 0 0) :=
  (Gated.signed D.s 1,D.G u)

private theorem freeze (D : Slice n) (V : Gated.Plan (arch J 0 0) p q) (ht : p = 0 ∨ Thin J D) :
    ∃ P : Submodule ℝ (Vec n), loss ⊤ P ≤ p+q ∧ ∀ u ∈ P, V.Same (center J D) (move J D u) := by
  induction V with
  | stop => exact ⟨⊤,by simp [loss],fun _ _ => trivial⟩
  | read f k ih =>
    obtain ⟨P,hp,h⟩ := ih (f (center J D)) ht
    let g := (Gated.bank f).comp D.G
    refine ⟨P ⊓ g.ker,?_,fun u hu => ?_⟩
    · rw [loss_chain,top_inf_eq]; have := row_cost P g; omega
    · rw [Gated.Plan.Same]
      have e : Gated.bank f (D.G u) = 0 := LinearMap.mem_ker.mp hu.2
      exact ⟨by rw [move,Gated.split_read,e,add_zero]; rfl,h u hu.1⟩
  | inspect x k ih =>
    obtain ⟨s,hs⟩ := ht.resolve_left (Nat.succ_ne_zero _) x
    obtain ⟨P,hp,h⟩ := ih (Gated.trace (center J D) x) (Or.inr (ht.resolve_left (Nat.succ_ne_zero _)))
    let g := (Wire J (!s) x).comp D.G
    refine ⟨P ⊓ g.ker,?_,fun u hu => ?_⟩
    · rw [loss_chain,top_inf_eq]; have := row_cost P g; omega
    · rw [Gated.Plan.Same]
      have a : Wire J (!s) x (D.G u) = 0 := LinearMap.mem_ker.mp hu.2
      have b := hs u
      refine ⟨?_,h u hu.1⟩
      rw [trace_wire,trace_wire]
      cases s <;> simp only [Bool.not_false,Bool.not_true] at a <;>
        simp only [center,clean,a,b,map_zero]

private theorem break_path (V : Gated.Plan (arch J 0 0) p q) (ok : Robust J V) (D : Slice n)
    (P : Submodule ℝ (Vec n)) (hp : loss ⊤ P < n)
    (same : ∀ u ∈ P, Box u → V.Same (center J D) (move J D u)) : False := by
  obtain ⟨u,hu,box,i,hit⟩ := normalize P hp
  have small : |Gated.signed D.s 1| ≤ 1 := by cases D.s <;> simp [Gated.signed]
  have good := (ok (center J D) ⟨small,by simp [center,clean,Box]⟩).1 (clean_safe _ _ _)
  apply (ok (move J D u) ⟨small,D.bound u box⟩).2 _ ((Gated.Plan.same_run (same u hu box)).mpr good)
  let x := key J D.s i
  refine ⟨x,?_⟩
  have e : Wire J D.s x (D.G u) = 2 := (at_key _ _ _ _ _ _).trans ((congrFun (D.active u) i).trans hit)
  have live : 0 < Gated.signed D.s (Gated.signed D.s 1) := by cases D.s <;> simp [Gated.signed]
  rw [move,Gated.DefectFamily.live_score _ live]
  change 1 ≤ min _ (max (Wire J D.s x (D.G u) - 1) 0)
  rw [e]; cases D.s <;> norm_num [Gated.signed]

/-- Full lower bound with no precision or coefficient restriction on the inspector. -/
theorem box_lower (hn : 0 < n) (V : Gated.Plan (arch J 0 0) p q) (ok : Robust J V) :
    n+1 ≤ p+q ∨ (0 < p ∧ J.Nonempty ∧ n ≤ p+q) := by
  have base : n ≤ p+q := by
    by_contra! bad
    obtain ⟨P,hp,h⟩ := freeze J (pure n true) V (Or.inr (fun x => ⟨_,silent J true x⟩))
    exact break_path J V ok _ P (hp.trans_lt bad) (fun u hu _ => h u hu)
  by_cases h : 0 < p ∧ J.Nonempty
  · exact Or.inr ⟨h.1,h.2,base⟩
  left
  by_contra! bad
  cases V with
  | stop =>
    apply break_path J _ ok (pure n true) ⊤ (by simpa [loss] using hn)
    exact fun _ _ _ => trivial
  | @read p q f k =>
    obtain ⟨D,hD⟩ := erase_first (Gated.bank f)
    have thin : p = 0 ∨ Thin J D := by
      by_cases e : p = 0
      · exact Or.inl e
      exact Or.inr (thin_disjoint J (not_nonempty_iff_eq_empty.mp (fun hj => h ⟨by omega,hj⟩)) D)
    obtain ⟨P,hp,r⟩ := freeze J D (k (f (center J D))) thin
    apply break_path J _ ok D P (by omega)
    intro u hu box
    rw [Gated.Plan.Same]
    exact ⟨by rw [move,Gated.split_read,hD u box,add_zero]; rfl,r u hu⟩
  | @inspect p q x k =>
    have e := not_nonempty_iff_eq_empty.mp (show ¬ J.Nonempty from fun hj => h ⟨by omega,hj⟩)
    obtain ⟨s,miss⟩ : ∃ s, x ∉ sites J s := by
      by_contra! all
      have hm := mem_inter.mpr (And.intro (all true) (all false))
      simp [common,e] at hm
    let D := pure n s
    obtain ⟨P,hp,r⟩ := freeze J D (k (Gated.trace (center J D) x)) (Or.inr (fun y => ⟨_,silent J s y⟩))
    apply break_path J _ ok D P (by omega)
    intro u hu _
    rw [Gated.Plan.Same]
    refine ⟨?_,r u hu⟩
    have a : Wire J s x (D.G u) = 0 := zero_off _ _ _ _ _ miss
    have b : Wire J (!s) x (D.G u) = 0 := silent J s x u
    rw [trace_wire,trace_wire]
    cases s <;> simp only [Bool.not_false,Bool.not_true] at b <;>
      simp only [center,clean,a,b,map_zero]
end
end CircuitAudit.Keys
