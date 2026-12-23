import Pure.TransportFeedbackTape
import Pure.TransportJoint
import Pure.TransportLazyCompile
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical Compensated
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] {M H : ℕ} {x x' : Full D M H} {fb fb' : ℕ → D}
variable (ref : D → Word (M*H+1)) (y : D → ℝ) (t : ℝ)

def capital (fb : ℕ → D) (x : Full D M H) (h : Clock.History G D) :=
  let e := aux ref fb x
  if admissible x ∧ cleanPath x h then exp (t * (potential e h - potential (G:=G) e [] - total (gain e) h - total (pathDrift ref fb y x) h) - t^2 * total (pathBudget x) h) else 0

omit [Fintype D] in
theorem past.expired {r k : ℕ} (a : past r x x') (b : r < k) : removals x k = removals x' k := by
  funext i; have u := a k b.le i; have v := a (k-1) (by omega) i
  unfold removals expires; simp only [alive] at u v
  cases h : (x i).1 <;> cases h' : (x' i).1 <;> simp [h,h'] at u v ⊢ <;> omega

theorem history_eq {r : ℕ} (a : past r x x') (h : Clock.History G D) (len : r+h.length ≤ H)
    (b : ∀ j, j < h.length → fb j = fb' j) :
    (cleanPath x h ↔ cleanPath x' h) ∧
    total (gain (aux ref fb x)) h = total (gain (aux ref fb' x')) h ∧
    total (pathDrift ref fb y x) h = total (pathDrift ref fb' y x') h ∧
    total (pathBudget x) h = total (pathBudget x') h := by
  induction h with
  | nil => simp [total,cleanPath]
  | cons o h ih =>
    simp only [List.length_cons] at len b
    obtain ⟨hc,hg,hd,hb⟩ := ih (by omega) (fun j hj => b j (by omega))
    have s := a.stock (k:=H-h.length) (by omega)
    have w := a.expired (k:=H-h.length) (by omega)
    simp only [total,cleanPath,w,hc,hg,hd,hb]
    cases o <;> simp [gain,pathDrift,pathBudget,avg,plus,minus,gradAt,values,aux,mass,s,b h.length (by omega)]

theorem capital_eq {r : ℕ} (a : past r x x') (h : Clock.History G D) (len : r+h.length ≤ H)
    (b : ∀ j, j < h.length → fb j = fb' j) :
    capital ref y t fb x h = capital ref y t fb' x' h := by
  obtain ⟨hc,hg,hd,hb⟩ := history_eq ref y a h len b
  have ep (l : Clock.History G D) (hl : r+l.length ≤ H) :
      potential (aux ref fb x) l = potential (aux ref fb' x') l := by
    have v : values (aux ref fb x) l = values (aux ref fb' x') l := by
      funext i; simp only [values,aux,a.stock (k:=H-l.length) (by omega)]
    unfold potential; rw [v]; rfl
  simp only [capital,hc,hg,hd,hb,a.admissible,ep h len,ep [] (by simp; omega)]
#print axioms capital_eq

variable [Fintype G] [Nonempty G] (P : G → D → ℝ) (η γ : ℝ)

omit [Fintype D] in
theorem reach_eq {r : ℕ} (a : past r x x') (h : Clock.History G D) (len : r+h.length ≤ H) :
    reach (weight M P (learn η γ (aux ref fb x))) h =
      reach (weight M P (learn η γ (aux ref fb' x'))) h := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    simp only [List.length_cons] at len
    have l : learn η γ (aux ref fb x) h = learn η γ (aux ref fb' x') h :=
      learn_congr η γ h (fun _ => rfl) (fun j hj => a.aux ref fb (j:=j) (by omega))
    rw [reach, reach, ih (by omega)]
    cases o <;> simp [weight,l]

omit [Fintype G] [Nonempty G] in
open Function in
theorem fresh_capital (hy : y ∈ stdSimplex ℝ D) (feed : (Fin H → D) → ℕ → D)
    (hfeed : ∀ u (i : Fin H), feed u i.val = u i) (h : Clock.History G D) (hj : h.length < H)
    (o : Option (G × D)) :
    avg (iid y H) (fun u => capital ref y t (feed u) x (o::h)) =
    avg (iid y H) (fun u => avg y (fun d => capital ref y t (update (feed u) h.length d) x (o::h))) := by
  refine Eq.trans ?_ (disintegrate hy feed hfeed hj (fun b d => capital ref y t (update b h.length d) x (o::h)) ?_)
  · simp
  · intro b c e; funext d
    apply capital_eq ref y t (r:=0) (fun _ _ _ => rfl) _ (by simp; omega)
    intro j hj'; simp only [List.length_cons] at hj'
    by_cases hjj : j = h.length
    · subst j; simp
    · simp [hjj,e j (by omega)]
#print axioms reach_eq
#print axioms fresh_capital

def factor (fb : ℕ → D) (x : Full D M H) (h : Clock.History G D) (u : Address D M H → Bool) (i : Bool × D) :=
  exp (t * ((∑ j, removeX (minus (aux ref fb x) h) j (u j)) + fresh (plus (aux ref fb x) h) i - pathDrift ref fb y x h none) - t^2 * pathBudget x h none)

theorem factor_mgf (ok : admissible x) (hm : 1 ≤ (M:ℝ)) (hy : y ∈ stdSimplex ℝ D)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (ht : |t| ≤ 1) (h : Clock.History G D) (hj : h.length < H) :
    avg (joint (tickLaw x (H-h.length))) (fun u => avg y (fun d =>
      Clock.step M P (learn η γ (aux ref fb x)) h (fun o => factor ref y t fb x h u (o.isSome,d)))) ≤ 1 := by
  have hw (l : Clock.History G D) : learn η γ (aux ref fb x) l ∈ stdSimplex ℝ G := (learn_mem _ _ _ _).1
  simp_rw [show ∀ u, avg y (fun d => Clock.step M P (learn η γ (aux ref fb x)) h (fun o => factor ref y t fb x h u (o.isSome,d))) = _ from fun u => pair_step hw hP M h y (factor ref y t fb x h u)]
  exact joint_mgf ok (Nat.sub_pos_of_lt hj) ⟨by positivity, one_div_le_one_div_of_le zero_lt_one hm |>.trans (by norm_num)⟩ hy
    (minus (aux ref fb x) h) (plus (aux ref fb x) h) (by intro; simp [minus,gradAt,grad_abs]) (by intro; simp [plus,gradAt,grad_abs]) t ht
#print axioms factor_mgf
