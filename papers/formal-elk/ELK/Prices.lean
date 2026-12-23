import ELK.Panels

namespace ELK
namespace Plan
variable {I : Type}

theorem prefix_eq (p : Plan I) (t u : I → Bool) (n : Nat)
    (h : ∀ i ∈ (p.trace t).take n, t i = u i) :
    (p.trace t).take n = (p.trace u).take n ∧
    ((p.trace t).length ≤ n → p.run t = p.run u) := by
  induction p generalizing n with
  | answer => exact ⟨rfl,fun _ => rfl⟩
  | ask i next ih =>
    cases n with
    | zero => simp [trace]
    | succ n =>
      simp only [trace,List.take_succ_cons,List.forall_mem_cons] at h
      obtain ⟨he,hr⟩ := ih (t i) n h.2
      simp only [trace,List.take_succ_cons,run,← h.1,he,List.length_cons,Nat.succ_le_succ_iff]
      exact ⟨trivial,hr⟩

/-- Follow an alternative legal tape for e more queries. The resulting tape
agrees with `t` except at e positions. The bound counts actual executions. -/
theorem delay [DecidableEq I] (p : Plan I) (t u : I → Bool) (n e : Nat)
    (h : ∀ i ∈ (p.trace t).take n, t i = u i)
    (safe : ∀ (v : I → Bool) (l : List I), l.length ≤ e →
      (∀ i, i ∉ l → v i = t i) → p.run v ≠ p.run u) :
    ∃ (v : I → Bool) (l : List I), l.length ≤ e ∧ (∀ i, i ∉ l → v i = t i) ∧
      n+e < (p.trace v).length := by
  let l := ((p.trace u).drop n).take e
  let v := fun i => if i ∈ l then u i else t i
  have hl : l.length ≤ e := by simp [l]; omega
  have hv : ∀ i, i ∉ l → v i = t i := by intro i hi; simp [v,hi]
  refine ⟨v,l,hl,hv,?_⟩
  have hu : ∀ i ∈ (p.trace u).take (n+e), u i = v i := by
    intro i hi
    rw [← List.take_append_drop n ((p.trace u).take (n+e)),List.take_take,
      Nat.min_eq_left (Nat.le_add_right ..),List.drop_take,Nat.add_sub_cancel_left] at hi
    by_cases hm : i ∈ l
    · simp [v,hm]
    · have ht := (List.mem_append.mp hi).resolve_right hm
      rw [← (p.prefix_eq t u n h).1] at ht
      exact ((hv i hm).trans (h i ht)).symm
  have he := (p.prefix_eq u v (n+e) hu).1
  exact Nat.lt_of_not_ge fun hs => safe v l hl hv ((p.prefix_eq v u _ (he ▸ fun i hi =>
    (hu i hi).symm : ∀ i ∈ (p.trace v).take (n+e), v i = u i)).2 hs)

end Plan

namespace Panels
variable {Q W : Type}

private theorem budget (l : List (Cell Q)) (n : Nat) :
    ∃ g : List Nat, g.Nodup ∧ g ⊆ List.range n ∧ n ≤ g.length + l.length ∧
      ∀ j ∈ g, ∀ q, (q,j) ∉ l := by
  induction l with
  | nil => exact ⟨_,List.nodup_range,fun _ h => h,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨g,hn,hs,hl,hg⟩ := ih
    refine ⟨g.erase i.2,hn.sublist (List.erase_sublist ..),List.Subset.trans (List.erase_subset ..) hs,
      ?_,?_⟩
    · by_cases hi : i.2 ∈ g
      · rw [List.length_erase_of_mem hi];simp;omega
      · simp [List.erase_of_not_mem hi];omega
    · intro j hj q hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (List.Nodup.not_mem_erase hn) hj
      · exact hg j (List.mem_of_mem_erase hj) q hm

theorem sparse_shared {v : Q → Bool} {r e : Nat} {t : Tape Q} (h : Sparse v e t) : Shared v r e t := by
  obtain ⟨l,hl,ht⟩ := h
  obtain ⟨g,hn,hs,hg,hm⟩ := budget l (2*r+1)
  exact ⟨g,hn,hs,by omega,fun j hj q => ht _ (hm j hj q)⟩

/-- `b` is a lower bound on the number of cells needed to exclude every
opposite world on w's pristine record: an integer multicover condition. -/
def Hard (obs : W → Q → Bool) (truth : W → Bool) (r : Nat) (w : W) (b : Nat) :=
  ∀ l : List (Cell Q), l.length < b → ∃ u, truth w ≠ truth u ∧
    (l.filter fun i => obs w i.1 != obs u i.1).length ≤ r

/-- One compiler for all e. It tolerates persistent cross-test panel damage.
Even competitors tolerating merely r individually bad cells pay the same
worst-case price on e individual faults at w. -/
theorem frontier [DecidableEq Q] (obs : W → Q → Bool) (truth : W → Bool) (r m : Nat) (w : W)
    (tree : Plan Q) (correct : ∀ u, tree.run (obs u) = truth u)
    (bound : ∀ u, (tree.trace (obs u)).length ≤ m) (pos : 0 < m)
    (hard : Hard obs truth r w (m*(r+1))) :
    (∃ a : Plan (Cell Q × Bool), ∀ e ≤ r, ∀ u t, Shared (obs u) r e (Plan.parity t) →
        a.run t = truth u ∧ (a.trace t).length ≤ 2*(m*(r+1)+e)) ∧
    (∀ p : Plan (Cell Q × Bool), (∀ u t, Sparse (obs u) r (Plan.parity t) → p.run t = truth u) →
      ∀ e ≤ r, ∃ t, Sparse (obs w) e (Plan.parity t) ∧ 2*(m*(r+1)+e) ≤ (p.trace t).length) := by
  constructor
  · refine ⟨(lift r tree (List.range (2*r+1))).expand, ?_⟩
    intro e he u t h
    obtain ⟨ha,hb⟩ := simulate tree _ _ he h
    rw [(Plan.expand_spec ..).1,(Plan.expand_spec ..).2,ha,correct]
    have := Nat.mul_le_mul_right (r+1) (bound u)
    exact ⟨rfl,by omega⟩
  · intro p hp e he
    let a := Plan.compress (fun _ => .fresh) p
    have liftTape (t : Tape Q) : ∃ v, Plan.parity v = t ∧ p.run v = a.run t ∧
        2*(a.trace t).length ≤ (p.trace v).length := by
      obtain ⟨v,hv,_,hr,hl⟩ := Plan.compress_spec p t (fun _ => .fresh) [] (fun _ => trivial)
      exact ⟨v,hv,hr,hl⟩
    have valid : ∀ u t, Sparse (obs u) r t → a.run t = truth u := by
      intro u t ht; obtain ⟨v,hv,hr,_⟩ := liftTape t
      exact hr.symm.trans (hp u v (hv.symm ▸ ht))
    let n := m*(r+1)-1
    have hpos := Nat.mul_pos pos (Nat.succ_pos r)
    let t := clean (obs w)
    let l := (a.trace t).take n
    obtain ⟨u,hu,hm⟩ := hard l (by unfold l n; rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (Nat.sub_lt hpos (by decide)))
    let v := fun i => if i ∈ l then t i else clean (obs u) i
    have hv : Sparse (obs u) r v := by
      refine ⟨_,hm,fun i hi => ?_⟩
      by_cases hi' : i ∈ l
      · simp [hi'] at hi; simp [v,hi',t,clean,hi]
      · simp [v,hi']
    have eq : ∀ i ∈ l, t i = v i := by intro i hi; simp [v,hi]
    obtain ⟨y,s,hs,hy,hl⟩ := a.delay t v n e eq (by
      intro z a' h' hz
      rw [valid w z ⟨a',by omega,hz⟩,valid u v hv]; exact hu)
    obtain ⟨x,hx,_,hc⟩ := liftTape y
    refine ⟨x,by rw [hx];exact ⟨s,hs,hy⟩,?_⟩
    unfold n at hl; omega

section Count
variable {A B : Type} [DecidableEq A] (key : B → A)
def part (l : List B) (x : A) := l.filter fun i => decide (key i = x)

theorem mem_part (i : B) (l : List B) (x : A) : i ∈ part key l x ↔ i ∈ l ∧ key i = x := by
  simp [part]

theorem sizes (l : List B) (xs : List A) (k : Nat) (nd : xs.Nodup)
    (h : ∀ x ∈ xs, k ≤ (part key l x).length) :
    xs.length*k ≤ l.length ∧ (l.length ≤ xs.length*k → ∀ x ∈ xs, (part key l x).length = k) := by
  induction xs generalizing l with
  | nil => simp
  | cons a xs ih =>
    let rest := l.filter fun i => decide (key i ≠ a)
    have split : (part key l a).length + rest.length = l.length := by
      unfold rest part
      clear h
      induction l with
      | nil => rfl
      | cons i l ih => by_cases e : key i = a <;> simp [e] at ih ⊢ <;> omega
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have eq (x) (hx : x ∈ xs) : part key rest x = part key l x := by
      have ne : x ≠ a := fun e => hn (e ▸ hx)
      unfold rest part; rw [List.filter_filter]; apply List.filter_congr
      intro i _; by_cases e : key i = x <;> simp [e,ne]
    have ha := h a List.mem_cons_self
    obtain ⟨hl,hr⟩ := ih rest hd (fun x hx => by rw [eq x hx]; exact h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro hb x hx; rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · rw [← eq x hm]; exact hr (by omega) x hm
end Count

end Panels
end ELK
