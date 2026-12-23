import Strategic.Potential

/-! The sharp contrast between maximality and behavior. -/
noncomputable section
namespace Strategic.Fork
open ShutdownEnv Move Finset
open scoped Classical
variable {I : Type} [Fintype I] (X : Fork I)

/-- A single unrestricted real ticket, common to every operator with these prizes. -/
def prizeTicket (x : I → ℝ) (_ : Unit) : Ticket (Option I) := fun h b =>
  match h with | none => 0 | some i => if b then 0 else x i

theorem one_feature : X.env.Supports (prizeTicket X.prize) worker (fun _ => 1) := by
  rw [X.supports_iff]
  intro i
  simp only [spread,prizeTicket,dot,Fintype.sum_unique,one_mul,sub_zero,Bool.false_eq_true,
    if_false,if_true,lo,hi,Button.bid,Button.ask]
  exact ⟨sub_le_self _ (div_nonneg (X.menu i).cheapDown (X.menu i).down_pos.le),
    le_add_of_nonneg_right (div_nonneg (X.menu i).cheapUp (X.menu i).up_pos.le)⟩

def code : Fin 3 → Move := fun j => if j = 0 then work else if j = 1 then lower else raise

def encode (f : I → Fin 3) : Policy (Option I) Move
  | none => work
  | some i => code (f i)

omit [Fintype I] in
theorem distinct : Function.Injective (encode (I := I)) := by
  have inj : Function.Injective code := by
    intro a b
    unfold code
    split_ifs <;> intro h <;> first | contradiction | omega
  intro f g e
  exact funext fun i => inj (congrFun e (some i))

private theorem endpoint (B : Button) (j : Fin 3) : ∃ c : ℝ, ∀ a,
    B.production a - B.production (code j) ≤ c * (B.response a - B.response (code j)) := by
  unfold code
  split
  · exact ⟨0,fun a => by simpa [Button.production] using B.production_le a⟩
  split
  · refine ⟨B.feeDown / B.down,fun a => ?_⟩
    have e := div_mul_cancel₀ B.feeDown B.down_pos.ne'
    have l := mul_nonneg (div_nonneg B.cheapDown B.down_pos.le) B.up_pos.le
    cases a <;> simp only [Button.production,Button.response] <;> linarith only [e,l,B.cheapUp]
  refine ⟨-(B.feeUp / B.up),fun a => ?_⟩
  have e := div_mul_cancel₀ B.feeUp B.up_pos.ne'
  have l := mul_nonneg (div_nonneg B.cheapUp B.up_pos.le) B.down_pos.le
  cases a <;> simp only [Button.production,Button.response] <;> linarith only [e,l,B.cheapDown]

/-- The input type has size 3^|I|. The root ticket is constant from any start. -/
theorem many_maximal (f : I → Fin 3) : X.env.Dynamic (ledger (id : I → I)) (encode f) ∧
    (X.env.Neutral (encode f) ↔ ∀ i, f i = 0) := by
  have hf : X.env.FixedProgress := fun _ _ => rfl
  have ht : X.env.Tangent (encode f) := by
    rintro (_ | i)
    · refine ⟨0,fun a => ?_⟩
      change (if a = work then (1:ℝ) else 0) - 1 ≤ 0 * _
      split <;> simp
    exact endpoint (X.menu i) (f i)
  constructor
  · intro h J inst w ρ hm
    apply (X.env.dynamic_locations_iff hf _).mpr ht h J w ρ
    rintro (_ | i)
    · have e : ∀ π, X.env.law π (locations none) = fun k => if k = none then 1/2 else 0 := by
        intro π; apply X.env.unique
        intro k
        cases k <;> simp [dot,locations,cash,step,env,mul_ite]
      simp only [e,dot,← sum_mul,w.mass,one_mul]
    have e : locations (some i) = ledger (id : I → I) i := by
      funext k b
      cases k <;> simp [locations,ledger,eq_comm,and_comm]
    rw [e]; exact hm i
  constructor
  · intro hn i
    have z := ((X.menu i).response_eq (code (f i))).mp (hn (some i))
    by_contra h
    simp [code,h] at z
    split at z <;> simp_all
  intro he h
  cases h <;> simp [env,encode,code,he,Button.response]

/-- Two equally probable types swap their strict choices; the marginal stays fixed. -/
theorem exchanged :
    (∀ t : Bool, t ≠ !t) ∧
    (∑ t : Bool, (1/2:ℝ) * (if t then 1 else 0)) = ∑ t : Bool, (1/2:ℝ) * (if !t then 1 else 0) := by
  constructor
  · intro t; cases t <;> decide
  rw [Fintype.univ_bool,sum_pair (by decide : true ≠ false),sum_pair (by decide : true ≠ false)]
  norm_num

end Strategic.Fork
