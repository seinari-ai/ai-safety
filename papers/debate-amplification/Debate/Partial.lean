import Debate.KW

/-! One paid bit, arbitrarily interleaved with visible speech. A uniform
prior over each of two observation fibres gives a useful converse even
when every pair of full worlds has a perfect distinguishing question. -/
noncomputable section
namespace Debate.Dispute
open Arena Block Spot Finset
variable {W Q H : Type} {D : Dispute W Q} {M : Set (W → Bool)} {p : Coin}
  {T : Block W} {k m : ℕ} {δ Δ : ℝ}

lemma Can.toss (hd : 1/2 ≤ δ) : D.Can M p k m δ := by
  refine ⟨.exit,.stop,Nat.zero_le _,(meets_iff _ _).mpr ?_⟩
  refine ⟨.mix half .done .done,fun w => ?_⟩
  change avg half (if D.root w then zero else one : Coin) (if D.root w then one else zero : Coin) ≤ δ
  cases h : D.root w <;> norm_num [avg,half,zero,one] <;> linarith

private lemma oriented_cost {w : W} {q : Q} {u : ℝ} (z : Bool)
    (hu : u ∈ (observed p (D.answer w q)).allows) (a b : ℝ) :
    avg u (if z then a else b) (if z then b else a) ≤ (D.law p q z w).worst a b := by
  cases z
  · change avg u b a ≤ _
    rw [← avg_flip]
    apply Band.le_worst
    unfold law oriented
    rcases he : D.answer w q with _|(_|_) <;>
      simp [he,Band.allows,observed,Band.free,Band.biased] at hu ⊢ <;> constructor <;> linarith
  · apply Band.le_worst; simpa [law,oriented] using hu

variable [Fintype H] [Nonempty H] {x y : H → W}

private lemma post (hx : ∀ i, D.root (x i) = true) (hy : ∀ i, D.root (y i) = false)
    (ht : D.Access p 0 T) (s : Plan (T.thenPlay (Arena.decide D.root))) :
    ∃ a : Coin, ∀ i, a.val ≤ risk s (x i) ∧ 1-a.val ≤ risk s (y i) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => risk s (x i)) univ_nonempty
  refine ⟨⟨_,risk_bounds s (x j)⟩,fun i => ⟨hj i (mem_univ i),?_⟩⟩
  have h := (ht.limited (hx j) (hy i)).lower (cap p).2 zero_le_one zero_le_one s
  rw [bayes_zero,min_self,one_mul,one_mul] at h
  exact sub_le_iff_le_add'.mpr h

lemma mean_affine (f : H → ℝ) (a b : ℝ) :
    mean (fun i => avg (f i) a b) = avg (mean f) a b := by
  have e : mean (fun _ : H => 1) = 1 := mean_constant _
  conv => rhs; unfold avg; arg 2; arg 1; arg 1; rw [← e]
  simp only [mean,avg,sum_add_distrib,← sum_mul,sum_sub_distrib]; ring

omit [Nonempty H] in
private lemma mean_mix (f g : H → ℝ) (q : ℝ) :
    mean (fun i => avg q (f i) (g i)) = avg q (mean f) (mean g) := by
  simp only [mean,avg,sum_add_distrib,← mul_sum]; ring

/-- The adversary chooses a distribution over fixed worlds before seeing
the question. The selected reply kernels may depend on that question. -/
def Gap (D : Dispute W Q) (p : Coin) (x y : H → W) (Δ : ℝ) :=
  ∀ q, ∃ u v : H → ℝ, (∀ i, u i ∈ (observed p (D.answer (x i) q)).allows) ∧
    (∀ i, v i ∈ (observed p (D.answer (y i) q)).allows) ∧ |mean u - mean v| ≤ Δ

private lemma inspect_mean {l r : Block W} (hl : D.Access p 0 l) (hr : D.Access p 0 r)
    (hx : ∀ i, D.root (x i) = true) (hy : ∀ i, D.root (y i) = false) (hg : D.Gap p x y Δ)
    (q : Q) (z : Bool) (s : Plan (l.thenPlay (Arena.decide D.root)))
    (t : Plan (r.thenPlay (Arena.decide D.root))) :
    1-Δ ≤ mean (fun i => risk (.follow (I := D.law p q z) s t) (x i) +
      risk (.follow (I := D.law p q z) s t) (y i)) := by
  obtain ⟨a,ha⟩ := post hx hy hl s
  obtain ⟨b,hb⟩ := post hx hy hr t
  obtain ⟨u,v,hu,hv,he⟩ := hg q
  let c := if z then a else b
  let d := if z then b else a
  have hc : |c.val - d.val| ≤ 1 := abs_le.mpr (by constructor <;> linarith [c.2.1,c.2.2,d.2.1,d.2.2])
  have e := (mul_le_of_le_one_right (abs_nonneg (mean u-mean v)) hc).trans he
  rw [← abs_mul] at e
  have hh := (abs_le.mp e).1
  have hw : 1-Δ ≤ mean (fun i => avg (u i) c d) + mean (fun i => avg (v i) (1-c.val) (1-d.val)) := by
    rw [mean_affine,mean_affine]; unfold avg; linarith
  rw [mean,mean,← add_div,← sum_add_distrib] at hw
  apply hw.trans; apply mean_mono; intro i
  rw [risk,risk]; apply add_le_add
  · refine le_trans ?_ (oriented_cost z (hu i) _ _)
    apply avg_mono ((observed p _).bounds (hu i)) <;> cases z <;> first | exact (ha i).1 | exact (hb i).1
  · refine le_trans ?_ (oriented_cost z (hv i) _ _)
    apply avg_mono ((observed p _).bounds (hv i)) <;> cases z <;> first | exact (ha i).2 | exact (hb i).2

/-- Each honest bit is constant on each of the two fibres. A liar can
therefore choose one common branch, even after a long public transcript. -/
private lemma average_lower (hx : ∀ i, D.root (x i) = true) (hy : ∀ i, D.root (y i) = false)
    (hf : ∀ f ∈ M, ∀ i j, f (x i) = f (x j) ∧ f (y i) = f (y j))
    (hd : 0 ≤ Δ) (hg : D.Gap p x y Δ) (h : D.Restricted M p k T) (hk : k = 1)
    (s : Plan (T.thenPlay (Arena.decide D.root))) :
    1-Δ ≤ mean (fun i => risk s (x i) + risk s (y i)) := by
  induction h with
  | stop =>
    obtain ⟨a,ha⟩ := post hx hy (Access.stop (D := D) (p := p) (k := 0)) s
    apply (sub_le_self 1 hd).trans
    rw [← mean_constant (H := H) 1]; apply mean_mono; intro i; linarith [(ha i).1,(ha i).2]
  | pick _ _ ih jh =>
    revert s; rw [thenPlay]; intro s; cases s with | mix q u v =>
    have he := avg_mono q.2 (ih hk u) (jh hk v)
    rw [avg_same,← mean_mix] at he
    apply he.trans; apply mean_mono; intro i; rw [risk,risk]; unfold avg; exact le_of_eq (by ring)
  | draw q _ _ ih jh =>
    revert s; rw [thenPlay]; intro s; cases s with | follow u v =>
    have he := avg_mono q.2 (ih hk u) (jh hk v)
    rw [avg_same,← mean_mix] at he
    apply he.trans; apply mean_mono; intro i
    simp only [risk,Band.worst,Band.fixed,max_self]; unfold avg; exact le_of_eq (by ring)
  | @say _ l r z f hm _ _ ih jh =>
    revert s; rw [speak,thenPlay]; intro s; cases s with | follow u v =>
    obtain ⟨j⟩ := ‹Nonempty H›
    let b := if z then f (x j) else f (y j)
    have e (w : W) := follow_bit (D := D) (z := z) (f := f) (b := b) (w := w) u v
    have hu (i : H) := add_le_add (e (x i) (by intro hz; unfold b; rw [← hz,hx]; exact (hf f hm i j).1))
      (e (y i) (by intro hz; unfold b; rw [← hz,hy]; exact (hf f hm i j).2))
    cases eb : b
    · exact (jh hk v).trans (mean_mono fun i => by simpa only [voice,eb,Bool.false_eq_true,↓reduceIte] using! hu i)
    · exact (ih hk u).trans (mean_mono fun i => by simpa only [voice,eb,↓reduceIte] using! hu i)
  | inspect q z hl hr _ _ =>
    cases hk
    revert s; rw [thenPlay]; intro s; cases s with | follow u v =>
    exact inspect_mean hl.access hr.access hx hy hg q z u v

theorem Can.one_lower (h : D.Can M p 1 m δ) (hx : ∀ i, D.root (x i) = true)
    (hy : ∀ i, D.root (y i) = false)
    (hf : ∀ f ∈ M, ∀ i j, f (x i) = f (x j) ∧ f (y i) = f (y j))
    (hd : 0 ≤ Δ) (hg : D.Gap p x y Δ) : (1-Δ)/2 ≤ δ := by
  obtain ⟨T,ht,_,hs⟩ := h
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp hs
  have e := (average_lower hx hy hf hd hg ht rfl s).trans
    ((mean_mono (fun i => add_le_add (hs (x i)) (hs (y i)))).trans_eq (mean_constant (H := H) (δ+δ)))
  linarith

end Debate.Dispute
