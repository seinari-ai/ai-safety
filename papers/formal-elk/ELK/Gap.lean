import ELK.Prices

/-! At most one hidden defect. The raw endpoints reveal a test outcome
by comparison, and neither endpoint alone suffices. -/
namespace ELK.Panels.One
variable {n : Nat}
abbrev Raw (n : Nat) := Cell (Fin n) × Bool

def obs (w : Option (Fin n)) (q : Fin n) := decide (w = some q)

def scan : List (Fin n) → Plan (Fin n)
  | [] => .answer false
  | q::qs => .ask q fun b => if b then .answer true else scan qs

theorem scan_spec (qs : List (Fin n)) (w : Option (Fin n)) :
    (scan qs).run (obs w) = qs.any (obs w) ∧ ((scan qs).trace (obs w)).length ≤ qs.length := by
  induction qs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons q qs ih => cases e : obs w q <;> simp [scan,Plan.run,Plan.trace,e,ih.1,ih.2]

theorem ideal (w : Option (Fin n)) : (scan (List.finRange n)).run (obs w) = w.isSome := by
  rw [(scan_spec ..).1]; cases w <;> simp [obs]

theorem hard (n r : Nat) : Hard (@obs n) Option.isSome r none (n*(r+1)) := by
  intro l hl; apply Classical.byContradiction; intro h
  have hq (q : Fin n) : r+1 ≤ (part Prod.fst l q).length := by
    apply Nat.lt_of_not_ge;intro hc
    refine h ⟨some q,Bool.false_ne_true,?_⟩
    simpa [part,obs,eq_comm] using hc
  have := (sizes Prod.fst l (List.finRange n) _ (List.nodup_finRange _) (fun q _ => hq q)).1
  rw [List.length_finRange] at this;omega

def Valid (r : Nat) (a : Plan (Raw n)) := ∀ w t,
  Shared (obs w) r r (Plan.parity t) → a.run t = w.isSome

theorem adaptive (hn : 0 < n) (r e b : Nat) (he : e ≤ r) :
    (∃ a : Plan (Raw n), Valid r a ∧ ∀ w t, Shared (obs w) r e (Plan.parity t) →
      (a.trace t).length ≤ b) ↔ 2*(n*(r+1)+e) ≤ b := by
  obtain ⟨⟨a,ha⟩,lower⟩ := frontier (@obs n) Option.isSome r n none (scan (List.finRange n))
    ideal (fun w => by simpa using (scan_spec (List.finRange n) w).2) hn (hard n r)
  constructor
  · rintro ⟨p,hp,hl⟩
    obtain ⟨t,h,hb⟩ := lower p (fun w t ht => hp w t (sparse_shared ht)) e he
    exact Nat.le_trans hb (hl _ t (sparse_shared h))
  · intro hb; exact ⟨a,fun w t h => (ha r (Nat.le_refl _) w t h).1,
      fun w t h => Nat.le_trans (ha e he w t h).2 hb⟩

/-- All rules whose answer is a function of a fixed list of raw endpoints. -/
def Static (r : Nat) (l : List (Raw n)) := ∃ p : (Raw n → Bool) → Bool,
  (∀ t u, (∀ i ∈ l, t i = u i) → p t = p u) ∧
  ∀ w t, Shared (obs w) r r (Plan.parity t) → p t = w.isSome

private theorem quota {r : Nat} {l : List (Raw n)} (h : Static r l) (q : Fin n) (a : Bool) :
    2*r+1 ≤ (part (fun i : Raw n => (i.1.1,i.2)) l (q,a)).length := by
  obtain ⟨p,hp,ok⟩ := h
  apply Nat.lt_of_not_ge; intro hs
  let s := part (fun i : Raw n => (i.1.1,i.2)) l (q,a)
  let base := fun i : Raw n => decide (i ∈ s.take r)
  let alt := fun i : Raw n => if i ∈ l then base i else decide (i.1.1 = q ∧ i.2 = a)
  have h0 : Sparse (obs (none : Option (Fin n))) r (Plan.parity base) := by
    refine ⟨(s.take r).map Prod.fst,by simp;omega,fun i hi => ?_⟩
    have hn (b) : (i,b) ∉ s.take r := fun h => hi (List.mem_map_of_mem h)
    simp [Plan.parity,base,hn,clean,obs]
  have h1 : Sparse (obs (some q)) r (Plan.parity alt) := by
    change s.length ≤ 2*r at hs
    refine ⟨(s.drop r).map Prod.fst,by simp;omega,fun i hi => ?_⟩
    have eq (b) : alt (i,b) = decide (i.1 = q ∧ b = a) := by
      unfold alt base;split
      · rename_i hm
        apply decide_eq_decide.mpr
        have hd : (i,b) ∉ s.drop r := fun h => hi (List.mem_map_of_mem h)
        have hmem : (i,b) ∈ s.take r ↔ (i,b) ∈ s := by
          conv => rhs; rw [← List.take_append_drop r s,List.mem_append]
          simp [hd]
        rw [hmem];simp [s,mem_part,hm]
      · rfl
    unfold Plan.parity;rw [eq,eq];cases a <;> simp [clean,obs,eq_comm]
  have e := hp base alt (fun i hi => by simp [alt,hi])
  rw [ok _ _ (sparse_shared h0),ok _ _ (sparse_shared h1)] at e
  contradiction

def every (n r : Nat) : List (Raw n) := (List.finRange n).flatMap fun q =>
  (List.range (2*r+1)).flatMap fun j => [((q,j),false),((q,j),true)]

private theorem flat_length {A B : Type} (l : List A) (f : A → List B) (k : Nat)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = k*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h,ih,Nat.mul_succ,Nat.add_comm]

theorem fixed (hn : 0 < n) (r b : Nat) :
    (∃ l : List (Raw n), Static r l ∧ l.length ≤ b) ↔ 2*(n*(2*r+1)) ≤ b := by
  constructor
  · rintro ⟨l,h,hb⟩
    let key := fun i : Raw n => (i.1.1,i.2)
    have hq (q : Fin n) : 2*(2*r+1) ≤ (part (fun i : Raw n => i.1.1) l q).length := by
      have eq : (part key l (q,false)).length + (part key l (q,true)).length =
          (part (fun i : Raw n => i.1.1) l q).length := by
        clear h hb
        induction l with
        | nil => rfl
        | cons i l ih =>
          by_cases e : i.1.1 = q <;> cases f : i.2 <;> simp [key,part,e,f] at ih ⊢ <;> omega
      have h₀ : 2*r+1 ≤ (part key l (q,false)).length := quota h q false
      have h₁ : 2*r+1 ≤ (part key l (q,true)).length := quota h q true
      omega
    have lo := (sizes (fun i : Raw n => i.1.1) l (List.finRange n) _ (List.nodup_finRange _)
      (fun q _ => hq q)).1
    rw [List.length_finRange,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc] at lo
    exact Nat.le_trans lo hb
  · intro h
    obtain ⟨a,ha,_⟩ := (adaptive hn r r _ (Nat.le_refl _)).mpr (Nat.le_refl _)
    let fill (t : Raw n → Bool) := fun i => if i ∈ every n r then t i else false
    refine ⟨every n r,⟨fun t => a.run (fill t),?_,?_⟩,?_⟩
    · intro t u ht; apply congrArg (fun v => a.run v); funext i; unfold fill
      split; exact ht i (by assumption); rfl
    · rintro w t ⟨g,hg,hs,hl,hr⟩
      apply ha w; refine ⟨g,hg,hs,hl,fun j hj q => ?_⟩
      have hm (z) : ((q,j),z) ∈ every n r := List.mem_flatMap.mpr
        ⟨q,List.mem_finRange _,List.mem_flatMap.mpr ⟨j,hs hj,by cases z <;> simp⟩⟩
      simpa [Plan.parity,fill,hm] using hr j hj q
    · unfold every
      rw [flat_length _ _ (2*(2*r+1)) (by intro q; rw [flat_length _ _ 2 (fun _ => rfl),List.length_range]),
        List.length_finRange,Nat.mul_assoc,Nat.mul_comm (2*r+1) n]
      exact h

end ELK.Panels.One
