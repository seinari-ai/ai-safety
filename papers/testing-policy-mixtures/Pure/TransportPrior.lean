import Pure.TransportClippedLaw

/-! Lifting a single pair of finite transcript priors to the m-row lower bound. -/
namespace TransportGame.Pool
open Finset Controlled Categorical
open scoped Classical
noncomputable section
variable {X G D I : Type} [Fintype D] [Fintype X] [Fintype I] [DecidableEq X]
  {w : I → ℝ} {p q r : I → D → ℝ} {h : ℕ} {ε τ δ B : ℝ}

def splice (x : X) (j : {y // y ≠ x} → I) (i : I) (y : X) := if h : y = x then i else j ⟨y,h⟩

theorem rearrange (x : X) (w : I → ℝ) (f : (X → I) → ℝ) :
    avg (joint (fun _ : X => w)) f =
    avg (joint (fun _ : {y // y ≠ x} => w)) (fun j => avg w (fun i => f (splice x j i))) := by
  have e (u : X → I) : splice x (fun y => u y) (u x) = u := by
    funext y; unfold splice; split <;> simp_all
  have v := remove (fun _ : X => w) x (fun i j => f (splice x j i))
  simp only [e] at v; rw [v]; simp only [avg,mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def nullLaw (G : Type) (p : I → D → ℝ) (u : X → I) (a : X × Option G) := p (u a.1)

def altLaw (G : Type) (p q r : I → D → ℝ) (x : X) (u : X → I) (a : X × Option G) :=
  if a.1 = x then answer (q (u x)) (r (u x)) a.2 else p (u a.1)

structure AffineSample (w : I → ℝ) (p q r : I → D → ℝ) (h : ℕ) (ε τ M : ℝ) : Prop where
  prior : w ∈ stdSimplex ℝ I
  equal : ∀ i, p i ∈ stdSimplex ℝ D
  first : ∀ i, q i ∈ stdSimplex ℝ D
  second : ∀ i, r i ∈ stdSimplex ℝ D
  far : ∀ i, ε ≤ tv (q i) (r i)
  slope : 0 ≤ M
  indist : ∀ f : (Fin h → D × D) → ℝ, (∀ u, f u ∈ Set.Icc (0:ℝ) 1) →
    avg w (fun i => avg (iid (pair (p i) (p i)) h) f - M*avg (iid (pair (q i) (r i)) h) f) ≤ τ

variable {M : ℝ}

theorem hard (H : AffineSample w p q r h ε τ M) :
    Hard (joint (fun _ : X => w)) (nullLaw G p) (altLaw G p q r) h τ M := by
  refine ⟨H.slope,?_⟩
  intro x k t
  let f (u : X → I) := clipped (nullLaw G p u) x t h - M * clipped (altLaw G p q r x u) x t h
  change avg (joint (fun _ : X => w)) f ≤ τ
  rw [rearrange x]
  have hw := joint_mem (P := fun _ : {y // y ≠ x} => w) (fun _ => H.prior)
  refine (avg_le hw (g := fun _ => τ) fun j => ?_).trans_eq (avg_const hw τ)
  obtain ⟨i₀⟩ : Nonempty I := by
    by_contra! emp; have := H.prior.2; simp at this
  let z := nullLaw G p (splice x j i₀)
  obtain ⟨g,hg,eq⟩ := clipped_law x z (fun a => H.equal _) t h
  refine le_trans (le_of_eq ?_) (H.indist g hg)
  congr 1; funext i; unfold f
  rw [eq _ _ (H.equal i) (H.equal i) _ ?_,eq _ _ (H.first i) (H.second i) _ ?_]
  · intro a; by_cases ha : a.1 = x <;> simp [altLaw,z,nullLaw,splice,ha]
  · intro a; by_cases ha : a.1 = x <;> simp [z,nullLaw,splice,ha,answer]

/-- A single finite pair-prior gap, with h samples from each law, suffices
for the stopped m-row common-mixture lower bound. -/
theorem affine_lower [Fintype G] [Nonempty G] {e : Audit (X × Option G) D}
    (solves : Solves e ε δ B) (H : AffineSample w p q r h ε τ M) :
    ((h:ℝ)+1) * Fintype.card X * (1-δ-M*δ-τ) ≤ B := by
  refine truncation_lower solves (joint_mem fun _ => H.prior) (hard H) ?_ ?_
  · intro u; refine ⟨fun _ x => p (u x),fun x => p (u x),?_,?_,?_⟩
    · funext a; rcases a with ⟨x,_|g⟩ <;> rfl
    · rintro ⟨x,_|g⟩ <;> exact H.equal _
    · obtain ⟨g⟩ := ‹Nonempty G›
      refine ⟨fun i => if i = g then 1 else 0,⟨fun i => by by_cases h : i = g <;> simp [h],by simp⟩,?_⟩
      intro x a; simp [ite_mul]
  · intro x u
    let K := fun _ : G => fun y => if y = x then q (u x) else p (u y)
    let Y := fun y => if y = x then r (u x) else p (u y)
    refine ⟨K,Y,?_,?_,?_⟩
    · funext a; rcases a with ⟨y,_|g⟩ <;> simp [K,Y,Categorical.law,altLaw,answer]
    · rintro ⟨y,_|g⟩ <;> by_cases hy : y = x <;> simp [K,Y,Categorical.law,hy,H.equal,H.first,H.second]
    · intro a ha; refine ⟨x,?_⟩
      simpa [K,Y,← sum_mul,ha.2] using H.far (u x)

theorem prior_lower [Fintype G] [Nonempty G] {e : Audit (X × Option G) D}
    (solves : Solves e ε δ B) (H : TwoSample w p q r h ε τ) :
    ((h:ℝ)+1) * Fintype.card X * (1-2*δ-τ) ≤ B := by
  have A : AffineSample w p q r h ε τ 1 :=
    ⟨H.prior,H.equal,H.first,H.second,H.far,zero_le_one,fun f hf => by simpa using H.indist f hf⟩
  convert affine_lower solves A using 1; ring

#print axioms prior_lower
end
end TransportGame.Pool
