import Sequential.First
import Sequential.Advantage

/-!
# A composition rule for distributed linear measurements

A readable kernel is closed under replacing each channel image by the
image of some point of that kernel. The witness point can vary by channel.
Duplicate a system, expose one new shared block, and ask for the sum of
the old gaps together with this shared block. Closure cuts the two copies
apart, forcing exact protocols to retain the entire ambient dimension.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Tower

variable {V Q X J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype X] [Fintype J] {C : Q → V →ₗ[ℝ] Vector X} {D : V →ₗ[ℝ] Vector J}

/-- A test for the exact lower bound which does not quantify over protocols. -/
def Closed (C : Q → V →ₗ[ℝ] Vector X) (K : Submodule ℝ V) :=
  ∀ v, (∀ q, ∃ w ∈ K, C q v = C q w) → v ∈ K

def Rigid (C : Q → V →ₗ[ℝ] Vector X) (D : V →ₗ[ℝ] Vector J) :=
  ∀ K : Submodule ℝ V, Closed C K → K ≤ D.ker → ∀ v ∈ K, v = 0

section Read
variable [FiniteDimensional ℝ V] [Nonempty X] {ss : List (Slot Q)}
    {F : V →ₗ[ℝ] Coord (total ss)}

omit [Fintype J] in
theorem closed (h : Reads (binary C) ss F) : Closed C F.ker := by
  induction ss with
  | nil => exact fun _ _ => show F _ = 0 from funext fun i => Fin.elim0 i
  | cons s ss ih =>
    obtain ⟨q,_,B,G,hG,he⟩ := h.binary_head
    intro v hv
    obtain ⟨w,hw,hw'⟩ := hv q
    refine (he v).mpr ⟨hw' ▸ ?_,ih hG v ?_⟩
    · exact ((he w).mp hw).1
    intro j
    obtain ⟨u,hu,hu'⟩ := hv j
    exact ⟨u,((he u).mp hu).2,hu'⟩

end Read

abbrev Row (Q X : Type) := Q × (Vector X →ₗ[ℝ] ℝ)

def silent (C : Q → V →ₗ[ℝ] Vector X) (l : List (Row Q X)) (v : V) :=
  ∀ r ∈ l, r.2 (C r.1 v) = 0

def Exact (C : Q → V →ₗ[ℝ] Vector X) :=
  ∃ l : List (Row Q X), l.length = finrank ℝ V ∧ ∀ v, silent C l v → v = 0

def Limit (C : Q → V →ₗ[ℝ] Vector X) (D : V →ₗ[ℝ] Vector J) :=
  ∀ ε : ℝ, 0 < ε → ∃ l : List (Row Q X), l.length = Fintype.card J ∧
    ∀ v, silent C l v → ‖D v‖ ≤ ε * ‖v‖

def Section (D : V →ₗ[ℝ] Vector J) (U : Vector J →ₗ[ℝ] V) :=
  ∀ z, D (U z) = z ∧ ‖U z‖ ≤ ‖z‖

/-- Scalar slots suffice for all the upper bounds in this construction. -/
abbrev slots (Q : Type) (n : ℕ) : List (Slot Q) := List.replicate n ⟨1,univ⟩

omit [Fintype J] in
theorem read [FiniteDimensional ℝ V] [Nonempty X] (C : Q → V →ₗ[ℝ] Vector X)
    (l : List (Row Q X)) : ∃ F, Reads (binary C) (slots Q l.length) F ∧
      ∀ v, F v = 0 → silent C l v := by
  induction l with
  | nil => exact ⟨_,.nil,by simp [silent]⟩
  | cons r l ih =>
    obtain ⟨G,hG,he⟩ := ih
    rw [List.length_cons,slots,List.replicate_succ]
    let B : Vector X →ₗ[ℝ] Coord 1 := LinearMap.pi fun _ => r.2
    refine ⟨_,hG.signal (q := r.1) (mem_univ _) B,fun v hv t ht => ?_⟩
    obtain ⟨hl,hr⟩ := (pack_zero _ _ _).mp hv
    rcases List.mem_cons.mp ht with rfl | ht
    · exact congrFun hl 0
    exact he v hr t ht

abbrev Twin (V J : Type) := (V × V) × Vector J

def merge {E X Y : Type} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] Vector X) (g : E →ₗ[ℝ] Vector Y) : E →ₗ[ℝ] Vector (X ⊕ Y) :=
  LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp f) (fun j => (LinearMap.proj j).comp g))

def part {X Y : Type} (f : X → Y) : Vector Y →ₗ[ℝ] Vector X :=
  LinearMap.pi fun i => LinearMap.proj (f i)

def one (J : Type) (b : Bool) : Twin V J →ₗ[ℝ] V :=
  (if b then LinearMap.snd ℝ V V else LinearMap.fst ℝ V V).comp (LinearMap.fst ℝ _ _)

def pair (C : Q → V →ₗ[ℝ] Vector X) (J : Type) (q : Bool × Q) :
    Twin V J →ₗ[ℝ] Vector (X ⊕ J) :=
  merge ((C q.2).comp (one J q.1)) (LinearMap.snd ℝ _ _)

def plus (D : V →ₗ[ℝ] Vector J) : Twin V J →ₗ[ℝ] Vector (J ⊕ J) :=
  merge (D.comp (one J false + one J true)) (LinearMap.snd ℝ _ _)

omit [Fintype X] [Fintype J] in
theorem plus_zero (u v : V) (z : Vector J) : plus D ((u,v),z) = 0 ↔ D (u+v) = 0 ∧ z = 0 := by
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
  · rintro ⟨hu,hz⟩
    ext (i|j)
    · exact congrFun hu i
    · exact congrFun hz j

omit [Fintype X] [Fintype J] in
theorem pair_eq (q : Q) (b : Bool) {u v u' v' : V} (z : Vector J)
    (h : C q (if b then v else u) = C q (if b then v' else u')) :
    pair C J (b,q) ((u,v),z) = pair C J (b,q) ((u',v'),z) := by
  ext (i|j)
  · cases b <;> exact congrFun h i
  · rfl

omit [Fintype X] in
theorem cut {K : Submodule ℝ (Twin V J)} (h : Closed (pair C J) K)
    {u v : V} (hv : ((u,v),0) ∈ K) : ((u,0),0) ∈ K ∧ ((0,v),0) ∈ K := by
  constructor
  · refine h _ ?_
    rintro ⟨b,q⟩
    cases b
    · exact ⟨_,hv,pair_eq q false _ rfl⟩
    · exact ⟨((0,0),0),K.zero_mem,pair_eq q true _ rfl⟩
  · refine h _ ?_
    rintro ⟨b,q⟩
    cases b
    · exact ⟨((0,0),0),K.zero_mem,pair_eq q false _ rfl⟩
    · exact ⟨_,hv,pair_eq q true _ rfl⟩

omit [Fintype X] in
theorem Rigid.pair (h : Rigid C D) : Rigid (Tower.pair C J) (plus D) := by
  intro K hk hd
  let L : V →ₗ[ℝ] Twin V J := (LinearMap.inl ℝ _ _).comp (LinearMap.inl ℝ _ _)
  let R : V →ₗ[ℝ] Twin V J := (LinearMap.inl ℝ _ _).comp (LinearMap.inr ℝ _ _)
  have hl : Closed C (K.comap L) := by
    intro v hv
    refine hk _ ?_
    rintro ⟨b,q⟩
    obtain ⟨w,hw,he⟩ := hv q
    refine ⟨((w,0),0),hw,pair_eq q b _ ?_⟩
    cases b
    · exact he
    · rfl
  have hr : Closed C (K.comap R) := by
    intro v hv
    refine hk _ ?_
    rintro ⟨b,q⟩
    obtain ⟨w,hw,he⟩ := hv q
    refine ⟨((0,w),0),hw,pair_eq q b _ ?_⟩
    cases b
    · rfl
    · exact he
  have hL : K.comap L ≤ D.ker := by
    intro v hv
    have hh := ((plus_zero (D := D) v 0 0).mp (hd hv)).1
    rwa [add_zero] at hh
  have hR : K.comap R ≤ D.ker := by
    intro v hv
    have hh := ((plus_zero (D := D) 0 v 0).mp (hd hv)).1
    rwa [zero_add] at hh
  rintro ⟨⟨u,v⟩,z⟩ hv
  have hz := ((plus_zero (D := D) u v z).mp (hd hv)).2
  subst z
  obtain ⟨hu,hv⟩ := cut hk hv
  rw [h _ hl hL u hu,h _ hr hR v hv]; rfl

end Sequential.Tower
