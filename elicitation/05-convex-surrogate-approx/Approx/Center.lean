import Approx.Rectangle

/-! # Centering all small disjoint rectangles

Compare two disjoint squares through a single spare block, then average
one square over relabelings. For a narrow rectangle, sample the short side
inside a square disjoint from the long side. The exchange estimate pays
for the deviation and the square estimate pays for the mean.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace ConvexReports.Approx.Arrange
open Ball

variable {X : Type*} [Fintype X] [DecidableEq X] {U : Mat X} {D : ℝ}
  {s t u v : Finset X} {l : ℕ}

def centered (U : Mat X) := ∀ i j, i ≠ j → (𝔼 p : Equiv.Perm X, U (p i) (p j)) = 0

theorem recenter (U : Mat X) {a b : X} (hab : a ≠ b) :
    centered (off U (𝔼 p : Equiv.Perm X, U (p a) (p b))) := by
  intro i j hij
  simp only [off,Equiv.apply_eq_iff_eq,if_neg hij,expect_sub_distrib,Fintype.expect_const,
    distinct U hij hab,sub_self]

theorem zero_rect (h : centered U) (hs : Disjoint s t) :
    (𝔼 p : Equiv.Perm X, rect U (s.map p.toEmbedding) (t.map p.toEmbedding)) = 0 := by
  simp only [rect,sum_map,Equiv.coe_toEmbedding,expect_sum_comm]
  exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => h i j (fun he => disjoint_left.mp hs hi (he.symm ▸ hj))

theorem Swaps.squares (h : Swaps U D) (hs : Disjoint s t) (hu : Disjoint u v)
    (h₁ : #s = l) (h₂ : #t = l) (h₃ : #u = l) (h₄ : #v = l)
    (hn : 3*l ≤ Fintype.card X) : |rect U s t - rect U u v| ≤ 3 * D * l := by
  obtain ⟨b,hb,hc⟩ := exists_subset_card_eq (show l ≤ #(t ∪ v)ᶜ by
    rw [card_compl]; have := card_union_le t v; omega)
  have hb' : Disjoint b (t ∪ v) := disjoint_compl_left.mono_left hb
  have hbt := hb'.mono_right (subset_union_left (s₁ := t) (s₂ := v))
  have hbv := hb'.mono_right (subset_union_right (s₁ := t) (s₂ := v))
  have ha := h.same hs hbt (h₁.trans hc.symm) (h₁.trans_le h₂.ge)
  have hd := h.same hbt.symm hbv.symm (h₂.trans h₄.symm) (h₂.trans_le hc.ge)
  have he := h.same hbv hu (hc.trans h₃.symm) (hc.trans_le h₄.ge)
  rw [turn h.flip t b,turn h.flip v b] at hd
  have hx : D * q l * q l ^ 3 = D * (l:ℝ) := by rw [← q_four l]; ring
  simp only [h₁,h₂,h₄,hc,hx,abs_le] at ha hd he
  exact abs_le.mpr (by constructor <;> linarith)

theorem Swaps.square (h : Swaps U D) (hz : centered U) (hs : Disjoint s t) (he : #s = #t)
    (hn : 3*#t ≤ Fintype.card X) : |rect U s t| ≤ 3 * D * #t := by
  have hh := avg_abs fun p : Equiv.Perm X => h.squares hs ((disjoint_map p.toEmbedding).mpr hs)
    he rfl (by simpa) (by simp) hn
  rwa [expect_sub_distrib,Fintype.expect_const,zero_rect hz hs,sub_zero] at hh

omit [Fintype X] in
theorem thin (f : X → ℝ) (hl : l ≤ #v) {x C : ℝ}
    (h : ∀ b ⊆ v, #b = l → |x - ∑ i ∈ b, f i| ≤ C) :
    |x - l * ((∑ i ∈ v, f i) / (#v:ℝ))| ≤ C := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin l) ≤ Fintype.card v by simpa using hl)
  let e (p : Equiv.Perm v) := (j.trans p.toEmbedding).trans (Function.Embedding.subtype _)
  have he (p) : univ.map (e p) ⊆ v := by
    intro i hi; obtain ⟨r,_,rfl⟩ := mem_map.mp hi; exact (p (j r)).property
  have hh := avg_abs fun p => h _ (he p) (by simp)
  have hf (i : Fin l) : (𝔼 p : Equiv.Perm v, f (e p i)) = (∑ i ∈ v, f i) / (#v:ℝ) := by
    rw [show (𝔼 p : Equiv.Perm v, f (e p i)) = 𝔼 a : v, f a.val from uniform (fun a : v => f a.val) (j i),
      expect_eq_sum_div_card,sum_coe_sort,card_univ,Fintype.card_coe]
  simpa only [sum_map,expect_sub_distrib,Fintype.expect_const,expect_sum_comm,hf,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

theorem Swaps.short (h : Swaps U D) (hz : centered U) (hs : Disjoint s t) (he : #s ≤ #t)
    (hn : 3*#t ≤ Fintype.card X) : |rect U s t| ≤ 4 * D * q #s * q #t ^ 3 := by
  rcases (card t).eq_zero_or_pos with ht|ht
  · simp [rect,card_eq_zero.mp ht]
  obtain ⟨b,hb,hc⟩ := exists_subset_card_eq (show #t ≤ #tᶜ by rw [card_compl]; omega)
  have hd : Disjoint b t := disjoint_compl_left.mono_left hb
  have ha := h.square hz hd hc hn
  have hm := thin (fun i => ∑ j ∈ t, U i j) (he.trans hc.ge) (x := rect U s t)
    (C := D * q #s * q #t ^ 3) (fun _ hu hv => h.same hs (hd.mono_left hu) hv.symm he)
  rw [hc] at hm
  have hu : |(#s:ℝ) * (rect U b t / (#t:ℝ))| ≤ (#s:ℝ) * (3*D) := by
    simp only [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ha) (by positivity)
  have hk : (#s:ℝ) ≤ q #s * q #t ^ 3 := by
    rw [← q_four #s,show q #s ^ 4 = q #s * q #s ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q_nonneg _) (q_mono he) _) (q_nonneg _)
  change |rect U s t - (#s:ℝ) * (rect U b t / (#t:ℝ))| ≤ _ at hm
  rw [abs_le] at hm hu ⊢
  constructor <;> linarith only [hm,hu,mul_le_mul_of_nonneg_left hk h.nonneg]

end ConvexReports.Approx.Arrange
