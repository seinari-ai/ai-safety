import Pure.UniversalPrior.HiddenGraph

/-! Sharp examples: count down m zeros to a one, then restart with either
m or m−1 zeros. The first disagreement from countdown q is at length
q+m+1. For m=0 the single state emits both bits. -/
namespace UniversalPrior.Hidden.Countdown
open Finset Primrec
open scoped Classical
variable {m : ℕ}
private abbrev State (m : ℕ) := Fin (m+1)
private def high (m : ℕ) : State m := ⟨m,by omega⟩
private def low (m : ℕ) : State m := ⟨m-1,by omega⟩
private def prev (i : State m) : State m := ⟨i.val-1,by omega⟩
private def route (i : State m) (a : Bool) : Bool × State m :=
  if i.val = 0 then (a || decide (0 < m),if a then high m else low m) else (false,prev i)
private noncomputable def ticket (i : State m) (a b : Bool) (j : State m) : ℝ :=
  if route i a = (b,j) then 1/2 else 0

private theorem lower_ticket (m : ℕ) (a : Bool) :
    Lower (fun z : State m × Bool × State m => ticket z.1 a z.2.1 z.2.2) := by
  let f (z : State m × Bool × State m) := if route z.1 a = z.2 then ((1,1) : ℕ × ℕ) else (0,0)
  have e (z) : val (f z) = ticket z.1 a z.2.1 z.2.2 := by
    rcases z with ⟨i,b,j⟩; simp only [f,ticket]; split <;> norm_num [val]
  exact ⟨_,(dom_finite f).comp fst,fun z _ => (e z).le,fun z _ h => ⟨0,h.trans_eq (e z).symm⟩⟩

private theorem total (i : State m) (a : Bool) : ∑ b, ∑ j, ticket i a b j = 1/2 := by
  unfold ticket; generalize route i a = r; rcases r with ⟨b,j⟩
  simp [ite_and]

noncomputable def chain (m : ℕ) : Chain (State m) where
  initial i := if i = 0 then 1 else 0
  init_sum := by simp
  init_comp := by
    let f (i : State m) := if i = 0 then ((1,0) : ℕ × ℕ) else (0,0)
    have e (i) : val (f i) = if i = 0 then 1 else 0 := by unfold f; split <;> simp [val]
    exact ⟨_,(dom_finite f).comp fst,fun i _ => (e i).le,fun i _ h => ⟨0,h.trans_eq (e i).symm⟩⟩
  step i b j := ticket i true b j + ticket i false b j
  step_comp := (lower_ticket m true).add (lower_ticket m false)
  sum i := by simp only [sum_add_distrib,total]; norm_num

private theorem exits (i j : State m) (b : Bool) : 0 < (chain m).step i b j ↔
    route i true = (b,j) ∨ route i false = (b,j) := by
  simp only [chain,ticket]; split <;> split <;> norm_num <;> tauto

private theorem down {i : State m} (h : 0 < i.val) {b j} :
    0 < (chain m).step i b j ↔ b = false ∧ j = prev i := by
  simp [exits,route,h.ne',eq_comm]

private theorem reach_down (i j : State m) (h : j.val ≤ i.val) : Reach (chain m) i j := by
  by_cases eq : i = j
  · subst j; exact ⟨[],by simp⟩
  have ne : i.val ≠ j.val := fun he => eq (Fin.ext he)
  have pos : 0 < i.val := by omega
  refine onward _ (t := prev i) ⟨[false],by rw [kernel_bit]; exact (down pos).mpr ⟨rfl,rfl⟩⟩ ?_
  exact reach_down (prev i) j (by simp [prev]; omega)
termination_by i.val
decreasing_by change i.val - 1 < i.val; omega

theorem connected (i j : State m) : Reach (chain m) i j := by
  have back : Reach (chain m) 0 (high m) := ⟨[true],by simp [exits,route]⟩
  exact onward _ (reach_down i 0 (by simp)) (onward _ back (reach_down _ j (by simp [high]; omega)))

private theorem zeros {i : State m} {x : Word} (h : x.length ≤ i.val)
    (p : 0 < future (chain m) i x) : x = List.replicate x.length false := by
  induction x generalizing i with
  | nil => simp
  | cons b x ih =>
    obtain ⟨j,hb,hx⟩ := pop _ p
    obtain ⟨rfl,rfl⟩ := (down (show 0 < i.val by simp at h; omega)).mp hb
    rw [List.length_cons,List.replicate_succ,← ih (i := prev i) (by simp [prev]; simp at h; omega) hx]

private theorem agree (i : State m) : ¬Short (chain m) i (i.val+m) := by
  rintro ⟨x,y,l,e,ne,hx,hy⟩
  cases x with
  | nil => simp at e; exact ne (List.length_eq_zero_iff.mp e.symm).symm
  | cons b x =>
    cases y with
    | nil => simp at e
    | cons d y =>
      obtain ⟨j,hb,hx'⟩ := pop _ hx
      obtain ⟨k,hd,hy'⟩ := pop _ hy
      simp only [List.length_cons,Nat.succ.injEq] at l e
      by_cases h : 0 < i.val
      · obtain ⟨rfl,rfl⟩ := (down h).mp hb
        obtain ⟨rfl,rfl⟩ := (down h).mp hd
        exact agree (prev i) ⟨x,y,by simp [prev]; omega,e,by simpa using ne,hx',hy'⟩
      · have hm : 0 < m := by omega
        have z : i.val = 0 := by omega
        simp [exits,route,z,hm,high,low] at hb hd
        have l₁ : x.length ≤ j.val := by rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp <;> omega
        have l₂ : y.length ≤ k.val := by rcases hd with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp <;> omega
        apply ne
        rw [zeros l₁ hx',zeros l₂ hy',e]
        have : b = d := (hb.elim And.left And.left).trans (hd.elim And.left And.left).symm
        rw [this]
termination_by i.val
decreasing_by change i.val - 1 < i.val; omega

private theorem prepend (i : State m) (x : Word) (h : 0 < future (chain m) 0 x) :
    0 < future (chain m) i (List.replicate i.val false ++ x) := by
  by_cases e : i.val = 0
  · have eq : i = 0 := Fin.ext e; simpa [eq] using h
  have hp := prepend (prev i) x h
  have len : i.val = (prev i).val+1 := by simp [prev]; omega
  rw [len,List.replicate_succ,List.cons_append]
  exact push _ ((down (show 0 < i.val by omega)).mpr ⟨rfl,rfl⟩) hp
termination_by i.val
decreasing_by change i.val - 1 < i.val; omega

private theorem split_zero (m : ℕ) : Split (chain m) 0 := by
  have a : 0 < (chain m).step 0 true (high m) := by simp [exits,route]
  have nil (i : State m) : 0 < future (chain m) i [] := by simp
  cases m with
  | zero => exact ⟨[true],[false],rfl,by simp,push _ a (nil _),push _ (t := low 0) (by simp [exits,route]) (nil _)⟩
  | succ m =>
    have b : 0 < (chain (m+1)).step 0 true (low (m+1)) := by simp [exits,route]
    have p := push _ a (prepend (high _) [] (nil _))
    have q := push _ b (prepend (low _) [true] (push _ a (nil _)))
    refine ⟨_,_,?_,?_,p,q⟩
    · simp [low,high]
    · simp only [high,low,Nat.add_sub_cancel,List.append_nil]
      intro eq
      have h := show true ∈ List.replicate (m+1) false by rw [(List.cons.inj eq).2]; simp
      simp at h

theorem exact_length (i : State m) (k : ℕ) : Short (chain m) i k ↔ i.val + m + 1 ≤ k := by
  constructor
  · rintro ⟨x,y,l,h⟩; by_contra! bad; exact agree i ⟨x,y,by omega,h⟩
  · intro hk
    obtain ⟨t,_,x,y,le,len,ne,hx,hy⟩ := short_origin _ (split_zero m)
    simp only [State,Fintype.card_fin] at le
    have e : t = 0 := by
      have h : t.val = 0 := by by_contra nz; exact agree t ⟨x,y,by omega,len,ne,hx,hy⟩
      exact Fin.ext h
    subst t
    exact ⟨_,_,by simp; omega,by simp [len],by simp [ne],prepend i _ hx,prepend i _ hy⟩

/-- Both optima in one irreducible chain of every positive size, including
one state. The first equivalence fixes the starting state, the second
permits any accessible recurrent start. -/
theorem optimal (n : ℕ) (hn : 0 < n) : ∃ c : Chain (Fin n), (∀ i j, Reach c i j) ∧
    (∃ i, ∀ k, Short c i k ↔ 2*n-1 ≤ k) ∧
    ∀ k, (∃ i, Access c i ∧ Closed c i ∧ Short c i k) ↔ n ≤ k := by
  obtain _|m := n
  · omega
  refine ⟨chain m,connected,⟨high m,fun k => ?_⟩,fun k => ?_⟩
  · rw [exact_length]; simp [high]; omega
  · constructor
    · rintro ⟨i,_,_,h⟩; have := (exact_length i k).mp h; omega
    · intro hk
      exact ⟨0,⟨[],by rw [flow_nil]; simp [chain]⟩,fun j _ => connected _ _,(exact_length _ _).mpr (by simpa using hk)⟩

#print axioms exact_length
#print axioms optimal
end UniversalPrior.Hidden.Countdown
