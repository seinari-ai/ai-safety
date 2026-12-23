import Pure.UniversalPrior.WeakTrial

/-! A replay step either changes the active priority suffix, or issues cuts at a
single level. Every demand and every cut recomputes eligibility against current
cuts and higher holes. -/
namespace UniversalPrior.Weak
noncomputable section
abbrev Menu := ℕ → Round → ℕ → List Hole → List Word → ℕ → List Word
abbrev Agenda := List (ℕ × Hole)
abbrev Ledger := List Word × Agenda
abbrev Poll := ℕ → ℕ × ℕ

def slots (a : Agenda) (j : ℕ) := (a.filter (fun r => r.1 == j)).map Prod.snd

def above (a : Agenda) (j : ℕ) := a.filter (fun r => decide (r.1 < j))

def stamp (i t : ℕ) := (span i + 1) * t

def showAt (m : Menu) (i : ℕ) (v : Round) (s : Ledger) (j t : ℕ) :=
  if depth i v j ≤ stamp i t then m i v j (past (slots s.2) j) s.1 t else []

def refresh (a : Agenda) (j n : ℕ) (xs : List Word) : Agenda :=
  xs.map (fun x => (j,x,n)) ++ above a j

def payments (b : PayCheck) (i : ℕ) (v : Round) (s : Ledger) (j k : ℕ) :=
  (slots s.2 j).flatMap (fun h => payList b i v s.1 (past (slots s.2) j) h k)

def advance (m : Menu) (b : PayCheck) (i : ℕ) (v : Round) (j k t : ℕ) (s : Ledger) : Ledger :=
  if (slots s.2 j).map Prod.fst = showAt m i v s j t then
    (payments b i v s j k ++ s.1,s.2)
  else (s.1,refresh s.2 j (stamp i t) (showAt m i v s j t))

def replay (m : Menu) (b : PayCheck) (f : Poll) (i : ℕ) (v : Round) : ℕ → Ledger
  | 0 => ([],[])
  | t+1 => advance m b i v (f t).1 (f t).2 t (replay m b f i v t)

abbrev Record := ℕ → Round → ℕ → Ledger

def trials (r : Record) : Event := fun i v y => ∃ t j h, h ∈ slots (r i v t).2 j ∧
  eligible i v (r i v t).1 (past (slots (r i v t).2) j) h y

def cuts (r : Record) : Event := fun i v y => ∃ t, y ∈ (r i v t).1

theorem cuts_mono (m : Menu) (b : PayCheck) (f : Poll) (i : ℕ) (v : Round) :
    ∀ n t, n ≤ t → ∀ y ∈ (replay m b f i v n).1, y ∈ (replay m b f i v t).1 := by
  intro n t ht y hy
  induction ht with
  | refl => exact hy
  | step h ih => rw [replay,advance]; split <;> simp [ih]

theorem cut_witness {m : Menu} {b : PayCheck} {f : Poll} {i : ℕ} {v : Round} {y : Word}
    (hy : cuts (replay m b f) i v y) : ∃ t j h, h ∈ slots (replay m b f i v t).2 j ∧
      eligible i v (replay m b f i v t).1 (past (slots (replay m b f i v t).2) j) h y ∧
      b ((i,v,y),(f t).2) = true ∧ y ∈ (replay m b f i v (t+1)).1 := by
  obtain ⟨t,ht⟩ := hy
  induction t with
  | zero => simp [replay] at ht
  | succ t ih =>
    have hm := ht
    rw [replay,advance] at ht
    split at ht
    · rcases List.mem_append.mp ht with hp|h
      · obtain ⟨h,hh,hp⟩ := List.mem_flatMap.mp hp
        exact ⟨t,_,h,hh,(mem_payList.mp hp).1,(mem_payList.mp hp).2,hm⟩
      · exact ih h
    · exact ih ht

end
end UniversalPrior.Weak
