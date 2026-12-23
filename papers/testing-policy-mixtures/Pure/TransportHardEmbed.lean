import Pure.TransportUnequal
import Pure.TransportPrior

/-! Hard priors survive alphabet extension and finite reindexing. Padding by
zero preserves the exact transcript law, even for tests on the larger space. -/
namespace TransportGame.Pool.Unequal
open Finset Categorical
open scoped Classical
noncomputable section
variable {I A D : Type} [Fintype I] [Fintype A] [Fintype D] {h : ℕ} {ε τ : ℝ}
  (e : A ↪ D)

def pad (p : A → ℝ) : D → ℝ := Function.extend e p (fun _ => 0)

omit [Fintype A] [Fintype D] in
theorem at_image (p : A → ℝ) (a : A) : pad e p (e a) = p a := e.injective.extend_apply _ _ _

omit [Fintype A] [Fintype D] in
theorem off_image (p : A → ℝ) {d : D} (hd : d ∉ Set.range e) : pad e p d = 0 :=
  Function.extend_apply' _ _ _ hd

theorem pad_mem {p : A → ℝ} (hp : p ∈ stdSimplex ℝ A) : pad e p ∈ stdSimplex ℝ D := by
  constructor
  · intro d; by_cases hd : d ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hd; rw [at_image]; exact hp.1 a
    · rw [off_image e p hd]
  · exact (Fintype.sum_of_injective e e.injective p (pad e p) (fun _ => off_image e p)
      (fun a => (at_image e p a).symm)).symm.trans hp.2

theorem pad_tv (p q : A → ℝ) : tv (pad e p) (pad e q) = tv p q := by
  unfold tv; congr 1; symm; apply Fintype.sum_of_injective e e.injective
  · intro d hd; simp [off_image e p hd,off_image e q hd]
  · intro i; rw [at_image,at_image]

theorem pad_avg (p : A → ℝ) (f : D → ℝ) : avg (pad e p) f = avg p (fun i => f (e i)) := by
  symm; apply Fintype.sum_of_injective e e.injective
  · intro d hd; rw [off_image e p hd,zero_mul]
  · intro i; rw [at_image]

theorem pad_iid (p : A → ℝ) (f : (Fin h → D) → ℝ) :
    avg (iid (pad e p) h) f = avg (iid p h) (fun u => f (e ∘ u)) := by
  induction h with
  | zero =>
    simp only [avg,iid,joint,Finset.univ_eq_empty,prod_empty,one_mul,Fintype.sum_unique]
    congr 1; exact Subsingleton.elim _ _
  | succ h ih =>
    rw [iid_cons,iid_cons,pad_avg]
    refine sum_congr rfl fun i _ => ?_; congr 1
    simp only
    rw [ih (fun u => f (Fin.cons (e i) u))]
    refine sum_congr rfl fun u _ => ?_; congr 2
    apply congrArg f; funext k; cases k using Fin.cases <;> simp

variable {w : I → ℝ} {p q : I → A → ℝ} {flip : A → A} {T : ℕ}

theorem _root_.TransportGame.Pool.Compared.embed {r : ℝ → ℝ → Prop} (H : Compared w p q flip T h ε r) (card : Fintype.card A ≤ Fintype.card D) :
    ∃ (m : ℕ) (u : Fin m → ℝ) (P Q : Fin m → D → ℝ) (g : D → D), Compared u P Q g T h ε r := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le card
  let j := (Fintype.equivFin I).symm
  let g := Function.extend a (a ∘ flip) id
  refine ⟨Fintype.card I,fun i => w (j i),fun i => pad a (p (j i)),fun i => pad a (q (j i)),g,
    ⟨fun i => H.prior.1 _,(j.sum_comp w).trans H.prior.2⟩,
    fun i => pad_mem a (H.live _),fun i => pad_mem a (H.base _),?_,?_,?_⟩
  · intro i; rw [pad_tv]; exact H.far _
  · intro i f; rw [pad_avg,pad_avg,H.convert]; simp [g,a.injective.extend_apply]
  · intro f hf
    simp_rw [pad_iid]
    let k (u : Fin T → A) (v : Fin h → A) := f (a ∘ u) (a ∘ v)
    have v (l : I → A → ℝ) := j.sum_comp (fun i => w i * avg (iid (p i) T) (fun u => avg (iid (l i) h) (k u)))
    have z := H.indist k (fun _ _ => hf _ _)
    unfold avg at z v ⊢
    rw [← v p,← v q] at z
    exact z

theorem equal (H : Unequal w p q flip h h ε τ) : TwoSample w p p q h ε τ := by
  refine ⟨H.prior,H.live,H.live,H.base,H.far,fun f hf => ?_⟩
  simp_rw [← zip_law]; exact H.gap _ (fun _ _ => hf _)

#print axioms Compared.embed
end
end TransportGame.Pool.Unequal
