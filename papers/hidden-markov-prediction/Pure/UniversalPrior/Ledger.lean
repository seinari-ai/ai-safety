import Pure.UniversalPrior.MaskedRates
import Pure.UniversalPrior.RawTree

/-! A cut keeps its early cell and transfers the balance to the opposite bit.
The comparison tree uses the final cuts. Only the issued marks and restart
edges enter the effective enumeration. -/
namespace UniversalPrior.Ledger
open Atomless Relation Finset Primrec Weak
open scoped Classical

variable (p : Masked.System) {T K : Event}
private def jump (K : Event) (i : ℕ) (v w : Round) : Prop := ∃ y, K i v y ∧ w = Masked.restart p v y

private abbrev Site := Word × Round
private noncomputable def left (K : Event) (i : ℕ) (s : Site) : Site :=
  (if K i s.2 s.1 then p.cell i s.1 else s.1++[p.x],s.2)
private noncomputable def right (K : Event) (i : ℕ) (s : Site) : Site :=
  (s.1++[!p.x],if K i s.2 s.1 then Masked.restart p s.2 s.1 else s.2)
private def branchTo (K : Event) (i : ℕ) (s t : Site) :=
  t = left p K i s ∨ t = right p K i s
private noncomputable def cash (i : ℕ) (s : Site) := Masked.scale p i s.2.2 * p.μ s.1
private noncomputable def face (i : ℕ) (s : Site) (y : Word) := if s.1 = y then cash p i s else 0
private def start (_ : ℕ) : Site := ([],initial)

private theorem cash_nn (i s) : 0 ≤ cash p i s :=
  mul_nonneg (p.rates.pos _ _).le (p.src.nonneg _)

private theorem paid_tree (h : Masked.Legal p T K) :
    (∀ i s, ReflTransGen (branchTo p K i) (start i) s → ∀ y, face p i s y ≤ 1) ∧
    ∀ i, Demand.Budget (reachSup (branchTo p K) start (face p) i) 1 := by
  apply tree_budget (b := cash p) (cash_nn p) (fun i => by simp [cash,start,initial,Masked.scale,p.rates.zero,p.src.root])
    (fun i s y => by unfold face; split <;> [exact cash_nn p _ _; exact le_rfl])
  intro i s
  let a := left p K i s
  let b := right p K i s
  have ne : a ≠ b := by
    by_cases hk : K i s.2 s.1 <;> simp [a,b,left,right,hk,Masked.restart]
    intro he _
    have h := congrArg List.length he
    rw [p.len,List.length_append,List.length_singleton] at h; unfold span at h; omega
  have cost : cash p i a + cash p i b ≤ cash p i s := by
    by_cases hk : K i s.2 s.1
    · simp only [cash,a,b,left,right,if_pos hk]
      rw [Masked.cancel p i s.2 s.1 (h.valid _ _ _ (h.issued _ _ _ hk)),mul_sub]; linarith
    · simp only [cash,a,b,left,right,if_neg hk,← mul_add]
      cases p.x <;> simp [p.src.step,add_comm]
  have down (t) (ht : t ∈ ({a,b} : Finset Site)) : s.1 <+: t.1 ∧ s.1.length < t.1.length := by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · dsimp [a,left]; split
      · exact ⟨(List.prefix_append _ _).trans (p.inside _ _),by rw [p.len]; unfold span; omega⟩
      · exact ⟨List.prefix_append _ _,by simp⟩
    · exact ⟨List.prefix_append _ _,by simp [b,right]⟩
  have hit (y) (hy : face p i s y ≠ 0) : s.1 = y := by
    by_contra he; exact hy (if_neg he)
  refine ⟨{a,b},fun t ht => by simpa only [mem_insert,mem_singleton,branchTo,a,b] using ht,?_,?_,
    fun y hy => (hit y hy) ▸ List.prefix_rfl⟩
  · intro t ht
    obtain ⟨hp,hl⟩ := down t ht
    exact ⟨hp,hl,fun y hy hty => (not_le.mpr hl) (by simpa only [← hit y hy] using hty.length_le)⟩
  intro F _
  by_cases hs : ∃ y ∈ F, face p i s y ≠ 0
  · obtain ⟨y,hy,he⟩ := hs
    obtain rfl := hit y he
    rw [sum_eq_single_of_mem (f := face p i s) _ hy (fun w _ hw => if_neg (Ne.symm hw)),
      sum_eq_zero (s := {a,b}) (fun t ht => if_pos ⟨_,hy,he,(down t ht).1⟩),add_zero]
    simp [face]
  · push Not at hs
    rw [sum_eq_zero hs,zero_add]
    refine le_trans (sum_le_sum (g := cash p i) (fun t _ => ?_)) ?_
    · split <;> [exact cash_nn p _ _; exact le_rfl]
    · rwa [sum_insert (by simpa using ne : a ∉ ({b} : Finset Site)),sum_singleton]

private def follow (K : Event) (i : ℕ) (v : Round) (x : Word) :=
  ReflTransGen (branchTo p K i) (start i) (x,v)

private theorem visit (h : Masked.Legal p T K) {i v y} (ht : T i v y) {x : Word}
    (hx : follow p K i v x) (hp : x <+: y) : follow p K i v y := by
  by_cases he : x = y
  · exact he ▸ hx
  have next : ∃ w : Word, follow p K i v w ∧ x.length < w.length ∧ w <+: y := by
    have hl : follow p K i v (left p K i (x,v)).1 := ReflTransGen.tail hx (.inl rfl)
    by_cases hk : K i v x
    · simp only [left,if_pos hk] at hl
      exact ⟨_,hl,by rw [p.len]; unfold span; omega,h.nested i v x y hk ht hp he⟩
    · have hr := ReflTransGen.tail hx (show branchTo p K i (x,v) (right p K i (x,v)) from .inr rfl)
      simp only [left,right,if_neg hk] at hr hl
      obtain ⟨_|⟨b,l⟩,rfl⟩ := hp
      · simp at he
      have hb : b = p.x ∨ b = !p.x := by cases b <;> cases p.x <;> simp
      rcases hb with rfl|rfl
      · exact ⟨_,hl,by simp,by simp [List.prefix_append_right_inj]⟩
      · exact ⟨_,hr,by simp,by simp [List.prefix_append_right_inj]⟩
  obtain ⟨w,hw,hl,hwy⟩ := next
  exact visit h ht hw hwy
termination_by y.length - x.length
decreasing_by have := hwy.length_le; omega

private theorem replay (h : Masked.Legal p T K) {i v} (hv : Masked.reach p K i v) : follow p K i v v.1 := by
  induction hv with
  | refl => exact .refl
  | @tail s t _ e ih =>
    obtain ⟨y,hk,rfl⟩ := e
    have hs := visit p h (h.issued i s y hk) ih (h.root _ _ _ (h.issued i s y hk))
    exact ReflTransGen.tail hs (.inr (by simp [right,hk,Masked.restart]))

private noncomputable def issuedMark (T : Event) (i : ℕ) (v : Round) (x : Word) :=
  if ∃ y, T i v y ∧ (x = y ∨ x = y++[!p.x]) then Masked.scale p i v.2 * p.μ x else 0

private theorem bill (h : Masked.Legal p T K) :
    (∀ i v, Masked.reach p K i v → ∀ x, issuedMark p T i v x ≤ 1) ∧
    ∀ i, Demand.Budget (reachSup (jump p K) (fun _ => initial) (issuedMark p T) i) 1 := by
  obtain ⟨hb,hd⟩ := paid_tree p h
  have claim (i v) (hv : Masked.reach p K i v) (x) :
      issuedMark p T i v x ≤ reachSup (branchTo p K) start (face p) i x := by
    have lub := reachSup_lub hb i x
    unfold issuedMark
    split
    · rename_i hh
      obtain ⟨y,hy,rfl|rfl⟩ := hh
      · exact lub.1 (.inr ⟨(x,v),visit p h hy (replay p h hv) (h.root _ _ _ hy),by simp [face,cash]⟩)
      · have hs := visit p h hy (replay p h hv) (h.root _ _ _ hy)
        have hr := ReflTransGen.tail hs (show branchTo p K i (y,v) (right p K i (y,v)) from .inr rfl)
        refine le_trans ?_ (lub.1 (.inr ⟨_,hr,rfl⟩))
        simp only [face,cash,right,if_true]
        apply mul_le_mul_of_nonneg_right _ (p.src.nonneg _)
        split
        · exact p.rates.rise _ _ _
        · exact le_rfl
    · exact lub.1 (.inl rfl)
  have bd (i v) (hv : Masked.reach p K i v) (x) : issuedMark p T i v x ≤ 1 :=
    (claim i v hv x).trans (by simpa using hd i {x} (by simp))
  refine ⟨bd,fun i F hf => le_trans (sum_le_sum ?_) (hd i F hf)⟩
  intro x _
  apply (reachSup_lub (Edge := jump p K) (root := fun _ => initial) (Mark := issuedMark p T) bd i x).2
  rintro _ (rfl|⟨v,hv,rfl⟩)
  · exact (reachSup_lub hb i x).1 (.inl rfl)
  · exact claim i v hv x

/-- Both the original trial and its right-child reservation are affordable,
including abandoned trials and cuts paid after deeper cuts. -/
theorem funding_both (h : Masked.Legal p T K)
    (ht : REPred (fun z : ℕ × Round × Word => T z.1 z.2.1 z.2.2))
    (hk : REPred (fun z : ℕ × Round × Word => K z.1 z.2.1 z.2.2)) :
    ∃ V : ℕ → Word → ℝ, Lower (fun z : ℕ × Word => V z.1 z.2) ∧ (∀ i, Semimeasure (V i)) ∧
      ∀ i v y, Masked.reach p K i v → T i v y → ∀ x, x = y ∨ x = y++[!p.x] → Masked.scale p i v.2 * p.μ x ≤ V i x := by
  have he : REPred (fun z : ℕ × Round × Round => jump p K z.1 z.2.1 z.2.2) := by
    let X := (ℕ × Round × Round) × Word
    have hv : Primrec (fun z : X => z.1.2.1) := fst.comp (snd.comp fst)
    have hr : Primrec (fun z : X => Masked.restart p z.1.2.1 z.2) :=
      (list_concat.comp snd (const (!p.x))).pair (p.rates.step.comp (snd.comp hv) snd)
    exact re_ex (re_and (re_pull hk ((fst.comp fst).pair (hv.pair snd)))
      (re_prim (Primrec.eq.comp (snd.comp (snd.comp fst)) hr)))
  have hm : Lower (fun z : ℕ × Round × Word => issuedMark p T z.1 z.2.1 z.2.2) := by
    let X := ℕ × Round × Word
    have hx : Primrec (fun z : X × Word => z.1.2.2) := snd.comp (snd.comp fst)
    have hr : REPred (fun z : X => ∃ y, T z.1 z.2.1 y ∧ (z.2.2 = y ∨ z.2.2 = y++[!p.x])) :=
      re_ex (re_and (re_pull ht ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair snd)))
        (re_prim ((Primrec.eq.comp hx snd).or (Primrec.eq.comp hx (list_concat.comp snd (const (!p.x)))))))
    have hd := lower_on hr (const (1,0)) (snd.comp snd) p.src.lower
    simpa only [issuedMark,Masked.scale,show val (1,0) = 1 by simp [val],one_mul,mul_ite,mul_zero] using p.rates.eff.mul hd
  obtain ⟨hb,hd⟩ := bill p h
  refine ⟨fun i => Demand.fund (reachSup (jump p K) (fun _ => initial) (issuedMark p T) i),
    Demand.lower (lower_reachSup he (const initial) hm hb) hd,
    fun i => ⟨(hd i).nn,(hd i).le [],(hd i).step⟩,?_⟩
  intro i v y hv hy x hx
  exact le_trans ((reachSup_lub (Edge := jump p K) (root := fun _ => initial) (Mark := issuedMark p T) hb i x).1
    (.inr ⟨v,hv,(if_pos ⟨y,hy,hx⟩).symm⟩)) ((hd i).meet x)

end UniversalPrior.Ledger
