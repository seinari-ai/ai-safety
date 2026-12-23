import MultiAgent.Blind

/-! Information normal form for deadlines and published plan fields.
The raw source is unchanged; each role settles at min(request, deadline).
The public wire can be any fixed projection of its settled plan. -/
namespace MultiAgent.Inspection
open Machine Compiler
variable {N : ℕ} {G : EmbeddedGame N} (C : Fin N → ℕ) (φ : Field G)

def time (p : Codes G) (i : Fin N) := min (p i).rank (C i)

noncomputable def run (p : Codes G) (O : ReflectiveOracle) := settle p O (time C p) φ

def Implements (P : Test G) (x : G.Play) (p : Codes G) (O : ReflectiveOracle) : Prop :=
  normal (run C φ p O) = x ∧ ∀ q, changed p q ≠ ∅ →
    P x (changed p q) (traceBook (changed p q) (run C φ q O))

def mask (S : Group N) (i : Fin N) (v : G.Play) : G.Play := fun j =>
  if j ∈ S ∧ C j < C i then v j else 0

def view (S : Group N) (i : Fin N) (z : G.Book) := mask C S i (fun j => φ j (z j))

abbrev Rule (G : EmbeddedGame N) := Fin N → G.Play → G.Move

def Feasible (P : Test G) (x : G.Play) : Prop :=
  ∀ S, S ≠ ∅ → ∃ d : Rule G, ∀ z : G.Book,
    P x S (splice S z fun i => d i (view C φ S i z))

theorem factor (v : G.Book → G.Play) (f : G.Book → G.Move)
    (h : ∀ z w, v z = v w → f z = f w) : ∃ d : G.Play → G.Move, ∀ z, d (v z) = f z := by
  classical
  refine ⟨fun a => if ha : ∃ w, v w = a then f ha.choose else 0, fun z => ?_⟩
  have hz : ∃ w, v w = v z := ⟨z,rfl⟩
  simp only [dif_pos hz]; exact h _ _ hz.choose_spec

/-- Blind challengers recover a whole causal family, even when the outsider
code has modal branches, arbitrary gates, and literal source tests. -/
theorem necessary_at {P : Test G} {x : G.Play} {p : Codes G} {O : ReflectiveOracle}
    (hp : Implements C φ P x p O) (S : Group N) (hn : S ≠ ∅) (D : Fin N → ℕ)
    (his : ∀ j ∈ S, C j = D j) (out : ∀ i, i ∉ S → time C p i ≤ D i) :
    ∃ d : Rule G, ∀ z : G.Book, P x S (splice S z fun i => d i (view D φ S i z)) := by
  obtain ⟨j,_⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  let L := Finset.univ.sup fun i => Blind.lim (p i).script
  have hl (i : Fin N) : Blind.lim (p i).script ≤ L :=
    Finset.le_sup (f := fun i => Blind.lim (p i).script) (Finset.mem_univ i)
  let R := Finset.univ.sup C
  let t := fun i => if i ∈ S then C i else time C p i
  let q := Blind.Q p S j R L
  have eq (z : G.Book) : time C (q z) = t := by
    funext i
    by_cases hi : i ∈ S
    · have h : C i ≤ R := Finset.le_sup (f := C) (Finset.mem_univ i)
      simp [time,q,Blind.Q,replace,hi,Blind.pad,t,min_eq_right h]
    · simp [time,q,Blind.Q,replace,hi,t]
  let b := fun z => normal (settle (q z) O t φ)
  have ex (i : Fin N) : ∃ d : G.Play → G.Move, ∀ z, i ∉ S → d (view D φ S i z) = b z i := by
    by_cases hi : i ∈ S
    · exact ⟨fun _ => 0, fun _ h => (h hi).elim⟩
    suffices ∃ d : G.Play → G.Move, ∀ z, d (view D φ S i z) = b z i by
      obtain ⟨d,hd⟩ := this
      exact ⟨d,fun z _ => hd z⟩
    apply factor (view D φ S i) (fun z => b z i)
    intro z w hv
    have he (l : Fin N) (hl : l ∈ S) (ht : t l < t i) : φ l (z l) = φ l (w l) := by
      have hc : D l < D i := by
        simp [t,hl,hi] at ht; rw [← his l hl]; exact lt_of_lt_of_le ht (out i hi)
      simpa [view,mask,hl,hc] using congrFun hv l
    simp only [b, normal, settle, q]
    rw [Blind.wires_eq p S j R L z w hl O t φ (t i) he, Blind.outsider p S j R L z w hl O _ i hi]
  choose d hd using ex
  refine ⟨d, fun z => ?_⟩
  have hs : changed p (q z) = S := Blind.exact_set p S j R L z hl
  have ht := hp.2 (q z) (hs ▸ hn)
  rw [hs, run, eq, Blind.trace] at ht
  have he : splice S z (fun i => d i (view D φ S i z)) = splice S z (b z) := by
    funext i a
    by_cases hi : i ∈ S <;> simp [splice, hi, hd]
  rw [he]; exact ht

theorem necessary {P : Test G} {x : G.Play} {p : Codes G} {O : ReflectiveOracle}
    (hp : Implements C φ P x p O) : Feasible C φ P x := fun S hn =>
  necessary_at C φ hp S hn C (fun _ _ => rfl) (fun _ _ => min_le_right ..)

private def guard (x : G.Play) (d : Group N → Rule G) :=
  sensor (Finset.univ.sup C) fun i obs _ =>
    let S := Finset.univ.filter fun j => obs (j,none) = false
    if S = ∅ then x i else d S i (mask C S i (decode obs))

private theorem guard_spec (x : G.Play) (d : Group N → Rule G) (O : ReflectiveOracle)
    (q : Codes G) (i : Fin N) (hi : q i = guard C x d) :
    let S := changed (fun _ => guard C x d) q
    normal (run C φ q O) i = if S = ∅ then x i else d S i (view C φ S i (run C φ q O)) := by
  let S := changed (fun _ => guard C x d) q
  have ht : time C q i = C i := by
    have h : C i ≤ Finset.univ.sup C := Finset.le_sup (f := C) (Finset.mem_univ i)
    simp [time,hi,guard,sensor,min_eq_right h]
  let v := wires q O (time C q) φ (C i)
  have hm : (Finset.univ.filter fun j => readings q i v (j,none) = false) = S := by
    ext j; simp [S, readings, hi]
  have hv : mask C S i v = view C φ S i (run C φ q O) := by
    funext j
    simp only [view, mask]
    split
    next hj => exact published q O (time C q) φ j _ (lt_of_le_of_lt (min_le_right ..) hj.2)
    next => rfl
  unfold guard at hi
  simp only [normal,run,settle,ht,sensor_enact O q _ i hi,decode_readings]
  rw [hm,hv]; rfl

theorem uniform {P : Test G} {x : G.Play} (h : Feasible C φ P x) :
    ∃ p, ∀ O, Implements C φ P x p O := by
  have ex (S : Group N) : ∃ d : Rule G, S ≠ ∅ → ∀ z : G.Book,
      P x S (splice S z fun i => d i (view C φ S i z)) := by
    by_cases hs : S = ∅
    · exact ⟨fun _ _ => 0,fun he => (he hs).elim⟩
    obtain ⟨d, hd⟩ := h S hs
    exact ⟨d,fun _ => hd⟩
  choose d hd using ex
  let p := fun _ : Fin N => guard C x d
  refine ⟨p, fun O => ⟨?_, ?_⟩⟩
  · funext i
    rw [guard_spec C φ x d O p i rfl, if_pos ((no_change p p).mpr rfl)]
  · intro q hn
    let S := changed p q
    let z := run C φ q O
    have he : traceBook S z = splice S z (fun i => d S i (view C φ S i z)) := by
      funext i a
      by_cases hi : i ∈ S
      · simp [traceBook, splice, hi]
      have eq := not_not.mp (mt (mem_changed p q i).mpr hi)
      simp only [traceBook, splice, if_neg hi]
      exact (guard_spec C φ x d O q i eq).trans (if_neg hn)
    rw [he]; exact hd S hn z

theorem implementation_iff (P : Test G) (x : G.Play) (O : ReflectiveOracle) :
    (∃ p, Implements C φ P x p O) ↔ Feasible C φ P x := by
  refine ⟨fun ⟨_,h⟩ => necessary C φ h, fun h => ?_⟩
  obtain ⟨p,hp⟩ := uniform C φ h
  exact ⟨p, hp O⟩

/-- What i can distinguish about a single changing j at its deadline. -/
def channel (i j : Fin N) (v : G.Plan) : G.Move := if C j < C i then φ j v else 0

variable (D : Fin N → ℕ) (ψ : Field G)

def Refines : Prop := ∀ i j : Fin N, i ≠ j → ∀ v w : G.Plan,
  channel C φ i j v = channel C φ i j w → channel D ψ i j v = channel D ψ i j w

theorem single (i j : Fin N) (z w : G.Book)
    (he : channel C φ i j (z j) = channel C φ i j (w j)) :
    view C φ {j} i z = view C φ {j} i w := by
  funext l
  by_cases e : l = j
  · subst l; simpa [view,mask,channel] using he
  · simp [view,mask,e]

/-- Compare two information structures on the entire implementable class at
any one target. The converse uses a one-changer reproduction test. -/
theorem comparison_iff (x : G.Play) (O U : ReflectiveOracle) :
    (∀ P : Test G, (∃ p, Implements D ψ P x p O) → ∃ p, Implements C φ P x p U) ↔
      Refines C φ D ψ := by
  simp only [implementation_iff]
  constructor
  · intro h i j hij v w hvw
    have take (z : G.Book) (b : G.Play) : splice {j} z b j = z j := by funext k; simp [splice]
    let P : Test G := fun _ S z => S = {j} → z i none = channel D ψ i j (z j)
    have ok : Feasible D ψ P x := by
      intro S _
      refine ⟨fun _ y => y j, fun z hs => ?_⟩
      subst S
      simp [take,splice,hij,channel,view,mask]
    obtain ⟨d,hd⟩ := h P ok {j} (Finset.singleton_ne_empty j)
    have read (a : G.Plan) : d i (view C φ {j} i (fun _ => a)) = channel D ψ i j a := by
      have hh := hd (fun _ => a) rfl
      rw [take] at hh; simpa [splice,hij] using hh
    rw [← read v, ← read w, single C φ i j (fun _ => v) (fun _ => w) hvw]
  · intro hr P hp S hn
    obtain ⟨d,hd⟩ := hp S hn
    have ex (i : Fin N) : ∃ f : G.Play → G.Move, ∀ z : G.Book,
        f (view C φ S i z) = d i (view D ψ S i z) := by
      apply factor (view C φ S i) (fun z => d i (view D ψ S i z))
      intro z w he
      apply congrArg (d i)
      funext j
      by_cases hj : j ∈ S
      · by_cases hij : i = j
        · subst j; simp [view,mask]
        have eq : channel C φ i j (z j) = channel C φ i j (w j) := by
          simpa [channel,view,mask,hj] using congrFun he j
        simpa [channel,view,mask,hj] using hr i j hij _ _ eq
      · simp [view,mask,hj]
    choose f hf using ex
    exact ⟨f,fun z => by simp only [hf]; exact hd z⟩

end MultiAgent.Inspection
