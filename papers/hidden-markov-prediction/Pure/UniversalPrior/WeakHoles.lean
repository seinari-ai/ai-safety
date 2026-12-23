import Pure.UniversalPrior.Weak

/-! Effective supermartingale for a co-enumerable family of holes. A positive
offer needs finitely many certificates that no earlier forbidden half was
entered. The full offer additionally certifies no current stake is at risk. -/
namespace UniversalPrior.Weak
open Primrec Atomless
open scoped Classical

theorem re_bounded {X : Type} [Primcodable X] {p : X × ℕ → Prop} {l : X → ℕ}
    (hl : Primrec l) (hp : REPred p) : REPred (fun x => ∀ i < l x, p (x,i)) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp hp
  let T := fun i (z : X × List ℕ) => b ((z.1,i),z.2.getD i 0) = true
  have ht : PrimrecRel T := Primrec.eq.comp (hb.comp (((fst.comp snd).pair fst).pair
    ((list_getD 0).comp (snd.comp snd) fst))) (const true)
  have ha : REPred (fun x => ∃ v : List ℕ, ∀ i ∈ List.range (l x), T i (x,v)) :=
    re_ex (re_prim (ht.forall_mem_list.comp (list_range.comp (hl.comp fst)) .id))
  refine ha.of_eq fun x => ?_
  simp only [List.mem_range]
  constructor
  · rintro ⟨v,hv⟩ i hi; exact (he _).mpr ⟨_,hv i hi⟩
  · intro h
    choose! w hw using fun i hi => (he _).mp (h i hi)
    refine ⟨List.ofFn (fun i : Fin (l x) => w i), fun i hi => ?_⟩
    simpa [T,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi] using hw i hi

variable {B : ℕ → List Hole} {P : ℕ → Set Path}

private def idle (B : ℕ → List Hole) (x : Word) :=
  ∀ k < x.length+1, ¬ ∃ i, (x.take k,x.length) ∈ B i

def cleared (I : Word → Prop) (x : Word) :=
  ∀ n < x.length, x[n]? = some false → I (x.take n)

theorem re_cleared {I : Word → Prop} (hi : REPred I) : REPred (cleared I) := by
  refine re_bounded (p := fun z : Word × ℕ => z.1[z.2]? = some false → I (z.1.take z.2)) list_length ?_
  have hn : PrimrecPred (fun z : Word × ℕ => ¬ z.1[z.2]? = some false) :=
    (Primrec.eq.comp (list_getElem?.comp fst snd) (const (some false))).not
  exact (re_or (re_prim hn) (re_pull hi (list_take.comp snd fst))).of_eq
    (fun _ => or_iff_not_imp_left.trans (by simp))

private noncomputable def capital (B : ℕ → List Hole) (x : Word) : ℝ :=
  if cleared (idle B) x then if idle B x then 1 else 1/2 else 0

private theorem lower_levels {A D : Word → Prop} (ha : REPred A) (hd : REPred D) :
    Lower (fun x => if A x then if D x then 1 else 1/2 else 0) := by
  obtain ⟨a,ha,ea⟩ := re_iff_prim_witness.mp ha
  obtain ⟨d,hd,ed⟩ := re_iff_prim_witness.mp hd
  let q := fun z : Word × ℕ => if a (z.1,z.2.unpair.1) then
    (if d (z.1,z.2.unpair.2) then (1,0) else (1,1)) else ((0,0) : ℕ × ℕ)
  have hq : Primrec q := Primrec.ite
    (Primrec.eq.comp (ha.comp (fst.pair (fst.comp (unpair.comp snd)))) (const true))
    (Primrec.ite (Primrec.eq.comp (hd.comp (fst.pair (snd.comp (unpair.comp snd))))
      (const true)) (const (1,0)) (const (1,1))) (const (0,0))
  refine ⟨q,hq,?_,?_⟩
  · intro x n
    dsimp only [q]
    split
    · rename_i h
      rw [if_pos ((ea x).mpr ⟨_,h⟩)]
      split
      · rename_i k; rw [if_pos ((ed x).mpr ⟨_,k⟩)]; norm_num [val]
      · split <;> norm_num [val]
    · split_ifs <;> norm_num [val]
  · intro x r hr
    dsimp only at hr
    split at hr
    · rename_i h
      obtain ⟨m,hm⟩ := (ea x).mp h
      split at hr
      · rename_i k
        obtain ⟨j,hj⟩ := (ed x).mp k
        exact ⟨Nat.pair m j,by simpa [q,hm,hj,val] using hr⟩
      · rename_i k
        have hk : ¬ d (x,0) = true := fun e => k ((ed x).mpr ⟨_,e⟩)
        refine ⟨Nat.pair m 0,?_⟩
        norm_num [q,hm,hk,val]; exact hr
    · exact ⟨0,hr.trans_le (val_nonneg _)⟩

private theorem capital_lower (he : REPred (fun h : Hole => ¬ ∃ i, h ∈ B i)) :
    Lower (capital B) := by
  have hi : REPred (idle B) := re_bounded (succ.comp list_length)
    (re_pull he ((list_take.comp snd fst).pair (list_length.comp fst)))
  exact lower_levels (re_cleared hi) hi

theorem cleared_step {I : Word → Prop} (x : Word) (b : Bool) :
    cleared I (x ++ [b]) ↔ cleared I x ∧ (b = false → I x) := by
  constructor
  · intro h
    constructor
    · intro n hn e
      have H := h n (by simp; omega) (by rwa [List.getElem?_append_left hn])
      rwa [List.take_append_of_le_length hn.le] at H
    · intro e
      have H := h x.length (by simp) (by simp [e])
      simpa using H
  · rintro ⟨h,k⟩ n hn
    simp only [List.length_append,List.length_singleton] at hn
    by_cases hl : n < x.length
    · rw [List.getElem?_append_left hl,List.take_append_of_le_length hl.le]; exact h n hl
    · have : n = x.length := by omega
      subst n; simpa using k

private theorem values (B : ℕ → List Hole) (x : Word) :
    capital B x = 0 ∨ capital B x = 1/2 ∨ capital B x = 1 := by
  unfold capital; split_ifs <;> simp

private theorem capital_super (B : ℕ → List Hole) : Super (capital B) := by
  have ub (x) : capital B x ≤ 1 := by rcases values B x with h|h|h <;> linarith
  refine ⟨fun x => ?_,ub _,fun x => ?_⟩
  · rcases values B x with h|h|h <;> linarith
  · by_cases h : cleared (idle B) x
    · by_cases d : idle B x
      · rw [show capital B x = 1 by simp [capital,h,d]]
        linarith only [ub (x ++ [false]),ub (x ++ [true])]
      · rw [show capital B x = 1/2 by simp [capital,h,d],
          show capital B (x ++ [false]) = 0 by simp [capital,cleared_step,d]]
        linarith only [ub (x ++ [true])]
    · simp [capital,cleared_step,h]

private theorem take_pref (α : Path) {k n : ℕ} (h : k ≤ n) :
    (pref α n).take k = pref α k := by
  apply List.ext_getElem (by simp [pref,h])
  intro i hi hi'; simp [pref]

private theorem safe_clear {α : Path} (ha : α ∈ safe B) (n : ℕ) : cleared (idle B) (pref α n) := by
  intro j hj hj' k hk
  rw [show (pref α n).length = n from List.length_ofFn] at hj
  rw [take_pref α hj.le,show (pref α j).length = j from List.length_ofFn] at hk ⊢
  rw [take_pref α (Nat.le_of_lt_succ hk)]
  rintro ⟨i,hi⟩
  apply ha i _ hi
  exact ⟨by simp [cyl,pref],by simpa [pref,List.getElem?_ofFn,hj] using hj'⟩

theorem hole_process (hb : Chosen P B) (he : REPred (fun h : Hole => ¬ ∃ i, h ∈ B i)) :
    ∃ r : Word → ℝ, Super r ∧ Lower r ∧ (∀ x, r x = 0 ∨ r x = 1/2 ∨ r x = 1) ∧
      (∀ i h, h ∈ B i → ∀ α ∈ safe B ∩ cyl h.1,
        r (pref α h.2) = 1/2 ∧ r (pref α (h.2+1)) = 1) := by
  refine ⟨capital B,capital_super B,capital_lower he,values B,?_⟩
  rintro i h hi α ⟨ha,hc⟩
  obtain ⟨_,hl,hev⟩ := hb.shape i h hi
  have hn : ¬idle B (pref α h.2) := by
    intro hh
    apply hh h.1.length (by simpa [pref] using Nat.lt_succ_of_le hl)
    change pref α h.1.length = h.1 at hc
    rw [take_pref α hl,hc,show (pref α h.2).length = h.2 from List.length_ofFn]
    exact ⟨i,hi⟩
  have hd : idle B (pref α (h.2+1)) := by
    rintro k _ ⟨j,hj⟩
    have h' := (hb.shape j _ hj).2.2
    simp only [pref,List.length_ofFn,Nat.even_add_one] at h'
    exact h' hev
  simp [capital,safe_clear ha,hn,hd]

#print axioms hole_process
end UniversalPrior.Weak
