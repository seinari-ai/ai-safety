import Pure.TransportPhysical

/-! A tick-indexed live tape can be sampled lazily, with no call on a quiet tick. -/
namespace TransportGame.Pool.Physical
open Finset
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {y : D → ℝ}

abbrev Visit (G D : Type) := Option (G × D × D)

def erase : List (Visit G D) → Clock.History G D
  | [] => []
  | none :: H => none :: erase H
  | some (g,a,_) :: H => some (g,a) :: erase H

def record (feed : ℕ → D) : Clock.History G D → List (Visit G D)
  | [] => []
  | none :: h => none :: record feed h
  | some (g,a) :: h => some (g,a,feed h.length) :: record feed h

omit [Fintype G] [Fintype D] in
theorem erase_record (feed : ℕ → D) (h : Clock.History G D) : erase (record feed h) = h := by
  induction h with
  | nil => rfl
  | cons o h ih => cases o <;> simp [record,erase,ih]

def lazyLaw (w : Clock.History G D → Option (G × D) → ℝ) (y : D → ℝ) (H : List (Visit G D)) : Visit G D → ℝ
  | none => w (erase H) none
  | some (g,a,b) => w (erase H) (some (g,a))*y b

def lazyWeight (M : ℕ) (P : G → D → ℝ) (p : Clock.History G D → G → ℝ) (y : D → ℝ) :=
  lazyLaw (weight M P p) y

private theorem shuffle {Z : Type} [Fintype Z] (w : Option (G × D) → ℝ) (q : Z → ℝ)
    (f : Z → Option (G × D) → ℝ) : avg q (fun x => ∑ o, w o * f x o) =
    ∑ o, w o * avg q (fun x => f x o) := by
  rw [avg_sum]; simp_rw [avg_scale]

private theorem lazy_aux (hy : y ∈ stdSimplex ℝ D) (w : Clock.History G D → Option (G × D) → ℝ)
    (f : List (Visit G D) → ℝ) (k : ℕ) (h : Clock.History G D) (H : List (Visit G D))
    (feed : (Fin k → D) → ℕ → D) (past : ∀ u, record (feed u) h = H)
    (future : ∀ u (i : Fin k), feed u (h.length+i.val) = u i) :
    avg (iid y k) (fun u => tree w (fun r => f (record (feed u) r)) k h) = tree (lazyLaw w y) f k H := by
  induction k generalizing h H with
  | zero => simp only [tree,past]; exact avg_const (joint_mem fun _ => hy) _
  | succ k ih =>
    have d : Nonempty D := by
      by_contra! eq
      have r := hy.2; simp at r
    have eh : erase H = h := by rw [← past (fun _ => Classical.choice d),erase_record]
    let tail (b : D) (v : Fin k → D) := feed (Fin.cons b v)
    have nex (b : D) (o : Option (G × D)) (v : Fin k → D) (i : Fin k) :
        tail b v ((o::h).length+i.val) = v i := by
      unfold tail; rw [List.length_cons,show h.length+1+i.val = h.length+i.succ.val by simp; omega,future,Fin.cons_succ]
    have rec0 (b : D) := ih (none::h) (none::H) (tail b) (by intro v; simp [record,tail,past]) (nex b none)
    have rec1 (g : G) (a b : D) := ih (some (g,a)::h) (some (g,a,b)::H) (tail b) (by
      intro v
      have e := future (Fin.cons b v) 0
      simp only [Fin.val_zero,add_zero,Fin.cons_zero] at e
      simp [record,tail,past,e]) (nex b (some (g,a)))
    rw [iid_cons,tree]; simp only [tree,shuffle]
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [Fintype.sum_prod_type,lazyLaw,eh]
    unfold tail at rec0 rec1
    simp_rw [rec0,rec1,avg_const hy]
    simp only [avg,mul_sum,mul_assoc]

theorem lazy_tree (hy : y ∈ stdSimplex ℝ D) (w : Clock.History G D → Option (G × D) → ℝ)
    (f : List (Visit G D) → ℝ) (k : ℕ) (feed : (Fin k → D) → ℕ → D)
    (hfeed : ∀ u (i : Fin k), feed u i.val = u i) :
    avg (iid y k) (fun u => tree w (fun h => f (record (feed u) h)) k []) = tree (lazyLaw w y) f k [] :=
  lazy_aux hy w f k [] [] feed (fun _ => rfl) (by simpa using hfeed)

#print axioms lazy_tree
end
end TransportGame.Pool.Physical
