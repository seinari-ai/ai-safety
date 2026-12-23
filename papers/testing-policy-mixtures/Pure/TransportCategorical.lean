import Pure.TransportUpper
import Pure.TransportCategoricalLower
import Pure.TransportCategoricalRealize
import Pure.TransportFeedback
import Pure.TransportRowRegret

/-! Categorical transport testing with one full-symbol query per turn.
An alphabet of size d costs 2md row cells, not one arm per subset. -/
namespace TransportGame.Categorical
open Real Finset Controlled
noncomputable section
variable {X G D : Type} [Fintype X] [Fintype G] [Fintype D] [Nonempty X] [Nonempty G] [Nonempty D]
  {ε δ : ℝ} {T : ℕ}

def size (X G D : Type) [Fintype X] [Fintype G] [Fintype D] : ℝ :=
  max (2 * Fintype.card X * Fintype.card D : ℝ) (Fintype.card G : ℝ)

theorem sample_upper (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hv : δ ≤ 1/4)
    (budget : 1024*size X G D*log (1/δ)/ε^2 ≤ T) :
    ∃ e : Experiment (X × Option G) D T, Solves (bounded e) ε δ T := by
  let N := size X G D
  have cg : (Fintype.card G : ℝ) ≤ N := le_max_right _ _
  have cx : (Fintype.card (Cell X D) : ℝ) ≤ N := by
    have e : (Fintype.card (Cell X D) : ℝ) = 2 * Fintype.card X * Fintype.card D := by
      simp [Cell]; ring
    rw [e]; exact le_max_left _ _
  have hn : 1 ≤ N := le_trans (by exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)) cg
  let η := rate ε √N
  let γ := rate ε N
  have er : η ∈ Set.Ioc (0:ℝ) 1 := rate_mem he hu (by simpa using sqrt_le_sqrt hn)
  have gr : γ ∈ Set.Ioc (0:ℝ) 1 := rate_mem he hu hn
  let r := policy η γ (cell (X := X) (G := G) (D := D))
  have hr (h) : r h ∈ (rows X D).carrier ∧ Mirror.interior (r h) := policy_mem η γ cell h
  let q := fun h => block (r h)
  let Z := fun h (o : Turn X G D) => 1-errorBit (r h) (cell o)
  let p := Mirror.policy η γ (fun o : Turn X G D => o.2.1) Z
  have hp (h) : p h ∈ stdSimplex ℝ G := (Mirror.policy_mem _ _ _ _ h).1
  have hq (h) : q h ∈ stdSimplex ℝ X := block_mem (hr h).1.1
  let z := total Z
  let cut := (T:ℝ) * (1/2+7*ε/32)
  let f := fun h => decide (z h < cut)
  obtain ⟨e,realized⟩ := realize T p q hp hq f
  refine ⟨e,?_,?_⟩
  · intro K y v fit
    refine ⟨bounded_converges e _,(realized K y v).1.le,?_⟩
    change 1-δ ≤ report e (law K y)
    rw [(realized K y v).2]
    have hw := play_mem K y p q v hp hq
    obtain ⟨u,hu,good⟩ := matched K y v fit
    let m := fun h g => 1-mean (r h) (source (K g) y)
    have hm (h g) : m h g ∈ Set.Icc (0:ℝ) 1 := score_mem (hr h).1 (hr h).2
      (source_mem y (z := K g) (fun x => v (x,some g)) (fun x => v (x,none)))
    have hz (h o) : Z h o ∈ Set.Icc (0:ℝ) 1 := by
      have a := error_mem (hr h).1 (hr h).2 (cell o)
      exact ⟨sub_nonneg.mpr a.2,sub_le_self _ a.1⟩
    have tail := (TransportGame.regret_tail (R := T*(7*ε/32)) T _ (fun o : Turn X G D => o.2.1) Z m u hw
      hz hm hu er gr (col_moment K y p v r hr)).trans (confidence cg hn he hd hv budget)
    rw [sub_le_comm]; apply le_trans _ tail
    rw [sub_eq_add_neg,← neg_one_mul]; apply tree_compare hw
    intro s hs
    have step (h o) : -(1/2:ℝ)+1*Z h o ≤ Z h o - ∑ i, u i * m h i := by
      simp only [m,mul_sub,mul_one,sum_sub_distrib,hu.2,← mean_blend,good _ (hr h).1]; linarith
    have b := total_le step s; rw [hs] at b
    simp only [f,decide_eq_true_eq]; unfold z cut; split_ifs <;> linarith
  · intro K y v far
    refine ⟨bounded_converges e _,(realized K y v).1.le,?_⟩
    change report e (law K y) ≤ δ
    rw [(realized K y v).2]
    have hw := play_mem K y p q v hp hq
    obtain ⟨u,hu,good⟩ := separated K y v far (show 7*ε/8 < ε by linarith)
    let m := fun h => blend K y (p h)
    have hm (h) : channel (m h) := blend_mem K y v (hp h)
    have tail := (regret_tail (R := T*(7*ε/32)) T _ cell m u hw hm hu er gr
      (row_moment K y p q)).trans (confidence cx hn he hd hv budget)
    apply le_trans _ tail
    rw [← one_mul (tree _ _ T []),← zero_add (1 * _)]; apply tree_compare hw
    intro s hs
    have step (h o) : 1-(1-7*ε/8)/2 + -1*Z h o ≤ errorBit (r h) (cell o) - mean u (m h) := by
      unfold Z m; linarith [good (p h) (hp h)]
    have b := total_le step s; rw [hs] at b
    simp only [f,decide_eq_true_eq]; unfold z cut; split_ifs <;> linarith

#print axioms sample_upper
#print axioms sample_lower
end
end TransportGame.Categorical
