import CircuitAudit.Dominance
import CircuitAudit.Flats

/-! Paired dense readouts. On the side-zero flat every observation can buy two
 gap dimensions. Even one off-flat observation breaks a tight schedule. -/
namespace CircuitAudit.Dense
open Finset Module Network
noncomputable section
variable (k : ℕ)
abbrev X := Bits (k+k)
abbrev V := Fin (k+1) → ℝ

def features (j : Fin k → Fin (k+k)) : Fin (k+1) → UnitReLU (k+k) :=
  Fin.cons ⟨0,1,0⟩ (fun i => ⟨1,0,Pi.single (j i) 1⟩)

def net : Net (k+k) (k+1) (k+1) where
  left := features k (Fin.castAdd k)
  right := features k (Fin.natAdd k)
  mixA s := if s then 1 else -1
  mixB s := if s then -1 else 1
  margin _ := 1
  slack _ := le_rfl

abbrev C := (net k).circuit 0 0
abbrev B := (net k).defects 0 0
abbrev A (s : Bool) := (B k).branch s

def total (w : V k) := ∑ i : Fin k, w i.succ

theorem reading (j : Fin k → Fin (k+k)) (x : X k) (w : V k) :
    row (features k j) x w = bit x.1 * w 0 + ∑ i : Fin k, (1+bit (x.2 (j i))) * w i.succ := by
  have nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
  rw [row_apply,Fin.sum_univ_succ]
  congr 1
  · simp [features,UnitReLU.act,relu,max_eq_left (nn _)]
  · apply sum_congr rfl
    intro i _
    have h := add_nonneg (show (0:ℝ) ≤ 1 from zero_le_one) (nn (x.2 (j i)))
    simp [features,UnitReLU.act,Pi.single_apply,ite_mul,relu,max_eq_left h]

def unit (i : Fin k) (j : Fin k) := decide (j = i)
def point (b : Bool) (x y : Fin k → Bool) : X k := (b,Fin.append x y)

theorem left (w : (C k).W) (b : Bool) (x y : Fin k → Bool) :
    (C k).a (point k b x y) w = bit b * w.1 0 + ∑ i : Fin k, (1+bit (x i))*w.1 i.succ := by
  change row (features k (Fin.castAdd k)) _ _ = _
  simp [reading,point,Fin.append_left]

theorem right (w : (C k).W) (b : Bool) (x y : Fin k → Bool) :
    (C k).b (point k b x y) w = bit b * w.2 0 + ∑ i : Fin k, (1+bit (y i))*w.2 i.succ := by
  change row (features k (Fin.natAdd k)) _ _ = _
  simp only [reading,point,Fin.append_right,LinearMap.snd_apply]

theorem single (i : Fin k) (v : V k) :
    (∑ j : Fin k, (1+bit (unit k i j))*v j.succ) = total k v + v i.succ := by
  simp [bit,unit,add_mul,sum_add_distrib,ite_mul,total]

theorem equal (s : Bool) (w : (C k).W) (x : X k) :
    (A k s).gap x w = 0 ↔ (C k).a x w = (C k).b x w := by
  change (if s then (1:ℝ) else -1) * (C k).a x w + (if s then -1 else 1) * (C k).b x w = 0 ↔ _
  cases s <;> simp <;> constructor <;> intro h <;> linarith

theorem kernel (s : Bool) (w : (C k).W) : w ∈ (A k s).K ↔
    w.1 0 = w.2 0 ∧ (∀ i : Fin k, w.1 i.succ = 0) ∧ ∀ i : Fin k, w.2 i.succ = 0 := by
  rw [DefectFamily.mem_K]
  simp only [equal]
  constructor
  · intro h
    let z := fun _ : Fin k => false
    have e := h (point k false z z)
    have a := h (point k true z z)
    simp only [left,right,z,bit,Bool.false_eq_true,if_false,if_true,zero_mul,zero_add,add_zero,one_mul] at e a
    refine ⟨by linarith,fun i => ?_,fun i => ?_⟩
    · have u := h (point k false (unit k i) z)
      rw [left,right,single] at u
      simp [bit,z,total] at u
      linarith
    · have u := h (point k false z (unit k i))
      rw [left,right,single] at u
      simp [bit,z,total] at u
      linarith
  · rintro ⟨e,ha,hb⟩ x
    change row (features k (Fin.castAdd k)) x w.1 = row (features k (Fin.natAdd k)) x w.2
    simp [reading,ha,hb,e]

private theorem off_flat (s : Bool) (T : Finset (X k)) (x : X k) (hx : x ∈ T) (b : x.1 = true) :
    0 < (A k s).nuisance T := by
  let v : V k := Pi.single 0 1
  have h : (v,v) ∈ (A k s).K := (kernel k s _).mpr (by simp [v])
  by_contra! bad
  have z := ((C k).mem_hidden.mp (loss_zero.mp (Nat.eq_zero_of_le_zero bad) h) x hx).1
  change row (features k (Fin.castAdd k)) x v = 0 at z
  simp [reading,b,v,bit] at z

theorem rank (s : Bool) : (A k s).risk ⊤ = 2*k+1 := by
  let f : Row (C k).W := (LinearMap.proj 0).comp (LinearMap.fst ..)
  have e : (A k s).K ⊓ f.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    obtain ⟨a,b,c⟩ := (kernel k s _).mp hw.1
    have h : w.1 0 = 0 := LinearMap.mem_ker.mp hw.2
    apply Prod.ext <;> apply funext
    · exact Fin.forall_fin_succ.mpr ⟨h,b⟩
    · exact Fin.forall_fin_succ.mpr ⟨a.symm.trans h,c⟩
  have d := loss_add (A k s).K f.ker
  rw [e,show dim (⊥ : Submodule ℝ (C k).W) = 0 from Submodule.finrank_eq_zero.mpr rfl] at d
  have pos := off_flat k s univ (point k true (fun _ => false) (fun _ => false)) (mem_univ _) rfl
  unfold DefectFamily.nuisance loss at pos
  have := row_cost (A k s).K f
  have dimW : finrank ℝ (C k).W = (k+1)+(k+1) := by
    change finrank ℝ (V k × V k) = _
    simp [finrank_prod,V]
  rw [DefectFamily.risk,loss_top,dimW]; omega

def diagonal := univ.image fun i : Fin k => point k false (unit k i) (unit k i)

private theorem invert (w : V k) (h : ∀ i : Fin k, total k w + w i.succ = 0) :
    ∀ i : Fin k, w i.succ = 0 := by
  have a (i : Fin k) : w i.succ = -total k w := by linarith [h i]
  have eq : total k w = (k:ℝ) * (-total k w) := by
    calc
      _ = ∑ _ : Fin k, -total k w := sum_congr rfl fun i _ => a i
      _ = _ := by simp
  have nz : (k:ℝ) + 1 ≠ 0 := by positivity
  have z := (mul_eq_zero.mp (show ((k:ℝ)+1) * total k w = 0 by linarith)).resolve_left nz
  intro i; rw [a,z,neg_zero]

private theorem diagonal_values (w : (C k).W) (h : w ∈ (C k).hidden (diagonal k)) :
    (∀ i : Fin k, w.1 i.succ = 0) ∧ ∀ i : Fin k, w.2 i.succ = 0 := by
  have eq (i : Fin k) := (C k).mem_hidden.mp h _ (mem_image_of_mem _ (mem_univ i))
  simp only [left,right,single,show bit false = 0 from rfl,zero_mul,zero_add] at eq
  exact ⟨invert k _ (fun i => (eq i).1),invert k _ (fun i => (eq i).2)⟩

theorem diagonal_risk (s : Bool) : (A k s).risk ((C k).hidden (diagonal k)) ≤ 1 := by
  let P := (C k).hidden (diagonal k)
  let f : Row (C k).W := (LinearMap.proj 0).comp (LinearMap.fst ..) - (LinearMap.proj 0).comp (LinearMap.snd ..)
  have le : P ⊓ f.ker ≤ (A k s).K := by
    intro w hw
    exact (kernel k s w).mpr ⟨sub_eq_zero.mp (LinearMap.mem_ker.mp hw.2),diagonal_values k w hw.1⟩
  have h := loss_anti P le
  rw [loss_chain,loss_zero.mpr (le_refl P),inf_idem,zero_add] at h
  exact h.trans (row_cost ..)

/-- All feasible tight branch slates lie inside the side-zero flat. -/
theorem forced_flat (s : Bool) (T : Finset (X k)) (ht : T.card ≤ k)
    (r : (A k s).risk ((C k).hidden T) ≤ 1) : ∀ x ∈ T, x.1 = false := by
  intro x hx
  by_contra! e
  have := off_flat k s T x hx (Bool.eq_true_of_not_eq_false e)
  have h := (A k s).accounting T
  rw [rank] at h
  have := (rowRank (C k).a).card_bound T
  have := (rowRank (C k).b).card_bound T
  simp only [C] at *
  omega

/-- A tight exact inspector stays on the flat on every safe, live transcript. -/
theorem live_flat {k : ℕ} (V : Gated.Plan (C k) k 1) (ok : ∀ z, V.run z ↔ (B k).Safe z)
    {s : Bool} (r : ℝ) (w : (C k).W) (hr : 0 < Gated.signed s r) (good : (B k).Safe (r,w)) :
    ∀ x ∈ V.seen (r,w), x.1 = false := by
  rw [← Gated.Plan.seen_slice]
  obtain ⟨hc,_,hb⟩ := (V.slice r).budget w
  apply forced_flat k s _ hc
  refine (loss_anti _ ?_).trans hb
  intro v hv
  apply (B k).safe_line hr w v
  intro a
  have same := (V.same_slice r w _).mpr (((V.slice r).same_iff w _).mpr (((V.slice r).free w).smul_mem a hv))
  exact (ok _).mp ((Gated.Plan.same_run same).mpr ((ok _).mpr good))

private theorem full : (C k).hidden (insert (point k true (fun _ => false) (fun _ => false)) (diagonal k)) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  obtain ⟨a,b⟩ := diagonal_values k w ((C k).hidden_anti (subset_insert ..) hw)
  obtain ⟨u,v⟩ := (C k).mem_hidden.mp hw _ (mem_insert_self ..)
  simp [left,right,a,b,bit] at u v
  apply Prod.ext <;> apply funext
  · exact Fin.forall_fin_succ.mpr ⟨u,a⟩
  · exact Fin.forall_fin_succ.mpr ⟨v,b⟩

private theorem gain (r : Rank (X k)) (T : Finset (X k)) (ht : T ⊆ diagonal k) :
    r.r (diagonal k) ≤ r.r T + ((diagonal k).card - T.card) := by
  have h := r.submod T (diagonal k \ T)
  rw [union_sdiff_of_subset ht] at h
  have b := r.card_bound (diagonal k \ T)
  rw [card_sdiff_of_subset ht] at b
  omega

theorem tradeoff (p q : ℕ) : Gated.Common (B k) p q ↔ 2*k+1 ≤ 2*p+q := by
  have small : (diagonal k).card ≤ k := card_image_le.trans (by simp)
  constructor
  · rintro ⟨T,ht,h⟩
    have a := (A k true).accounting T
    rw [rank] at a
    have := (rowRank (C k).a).card_bound T
    have := (rowRank (C k).b).card_bound T
    have r : (A k true).risk ((C k).hidden T) ≤ q := h true
    simp only [C] at *
    omega
  · intro fit
    by_cases more : k < p
    · refine ⟨insert (point k true (fun _ => false) (fun _ => false)) (diagonal k),(card_insert_le _ _).trans (by omega),fun s => ?_⟩
      rw [full,DefectFamily.risk,loss_zero.mpr bot_le]; omega
    obtain ⟨T,ht,he⟩ := exists_subset_card_eq (min_le_right p (diagonal k).card)
    refine ⟨T,by omega,fun s => ?_⟩
    have := gain k (rowRank (C k).a) T ht
    have := gain k (rowRank (C k).b) T ht
    have := (A k s).accounting T
    have := (A k s).accounting (diagonal k)
    have := (A k s).nuisance_mono ht
    have := diagonal_risk k s
    change (A k s).risk ((C k).hidden T) ≤ _
    simp only [C] at *
    omega

/-- Zero slack: the empty seed succeeds, the full domain fails. -/
theorem strict_flat (s : Bool) :
    (A k s).Fits ∅ ((A k s).closure ∅) k 1 ∧ ¬ (A k s).Fits ∅ univ k 1 := by
  obtain ⟨T,ht,h⟩ := (tradeoff k k 1).mpr le_rfl
  have cuts : (A k s).Cuts ∅ k 1 := ((A k s).cuts_iff _ _ _).mpr ⟨T,ht,by rw [empty_union]; exact h s⟩
  obtain ⟨S,hs,hf⟩ := ((A k s).slack_synthesis _ _ _).mp cuts
  have e : S = ∅ := by
    unfold DefectFamily.width at hs
    rw [CircuitClass.hidden_empty,rank] at hs
    exact card_eq_zero.mp (by omega)
  subst S
  rw [empty_union] at hf
  refine ⟨hf,fun bad => ?_⟩
  have high := off_flat k s univ (point k true (fun _ => false) (fun _ => false)) (mem_univ _) rfl
  have le := bad.1
  dsimp only at le
  rw [rank,CircuitClass.hidden_empty,loss_zero.mpr le_rfl] at le
  omega

theorem mixed (p q : ℕ) (hp : 0 < p) :
    (∃ V : Gated.Plan (C k) p q, ∀ z, V.run z ↔ (B k).Safe z) ↔ 2*k+1 ≤ 2*p+q := by
  have dom (t : Bool) : (net k).Dominates true t := by simp [Net.Dominates,net]
  rw [← tradeoff]
  refine ⟨?_,fun h => Gated.construct _ (Gated.common_suffices _ hp h)⟩
  intro ok
  obtain ⟨T,ht,h⟩ := ((A k true).cut_iff _ _).mp
    (Gated.branch_necessary _ ((Gated.condition_iff _).mp ok) true)
  exact ⟨_,ht,fun s => ((net k).support_risk 0 0 (dom s) T).trans h⟩
end
end CircuitAudit.Dense
