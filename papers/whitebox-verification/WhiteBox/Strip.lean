import WhiteBox.Triple

/-! The Motzkin–Schmidt width and the restricted minimum gain of three cube rows.
Both suprema use strict lower cuts. Triples always have distinct *indices*;
a repeated point forces width zero. -/
namespace WhiteBox.Robust
noncomputable section
variable {B : Type} {n m : ℕ} {r : ℝ}

/-- Every strip through three labelled points has perpendicular width greater than r.
The pairwise inequalities are equivalent to containment in a projection interval of length d. -/
def Wide (X Y : Vec B) (r : ℝ) : Prop :=
  ∀ T : Finset B, T.card = 3 → ∀ u v : ℝ, u^2+v^2 = 1 → ∀ d : ℝ,
    (∀ i ∈ T, ∀ j ∈ T, |(u*X i+v*Y i)-(u*X j+v*Y j)| ≤ d) → r < d

def widths (n : ℕ) : Set ℝ := {r | ∃ X Y : Vec (Fin n),
  (∀ i, X i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, Y i ∈ Set.Icc (0:ℝ) 1) ∧ Wide X Y r}

def gains (B : Type) : Set ℝ := {r | ∃ a : Fin 3 → Mask B, Tests a r}

def width (n : ℕ) : ℝ := sSup (widths n)

def gamma (B : Type) : ℝ := sSup (gains B)

private theorem width_ne (n : ℕ) : (widths n).Nonempty := by
  refine ⟨-1,0,0,by simp,by simp,fun T ht _ _ _ d h => ?_⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) ((abs_nonneg _).trans (h i hi i hi))

private theorem gain_ne (B : Type) : (gains B).Nonempty := by
  exact ⟨-1,fun _ => ⟨0,by simp⟩,fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨0,lt_of_lt_of_le (by norm_num) (abs_nonneg _)⟩⟩

private theorem width_bdd (hn : 3 ≤ n) : BddAbove (widths n) := by
  refine ⟨1,?_⟩
  rintro r ⟨X,Y,hX,hY,h⟩
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ (Finset.univ : Finset (Fin n)).card by simpa)
  apply (h T ht 1 0 (by norm_num) 1 ?_).le
  intro i _ j _
  simp only [one_mul,zero_mul,add_zero]
  exact abs_sub_le_iff.mpr ⟨by linarith [(hX i).2,(hX j).1],by linarith [(hX j).2,(hX i).1]⟩

private theorem gain_bdd [Fintype B] (hn : 3 ≤ Fintype.card B) : BddAbove (gains B) := by
  classical
  refine ⟨1,?_⟩
  rintro r ⟨a,h⟩
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ (Finset.univ : Finset B).card by simpa)
  obtain ⟨i,j,k,hij,hik,hjk,_⟩ := Finset.card_eq_three.mp ht
  obtain ⟨l,hl⟩ := h i j k hij hik hjk 0 0 (by norm_num) (by norm_num)
  simp only [zero_mul,add_zero] at hl
  exact hl.le.trans ((a l).property i)

private theorem perpendicular (x y : ℝ) : ∃ u v : ℝ, u^2+v^2 = 1 ∧ u*x+v*y = 0 := by
  by_cases hz : x^2+y^2 = 0
  · exact ⟨1,0,by norm_num,by simp; nlinarith [sq_nonneg y]⟩
  have hp : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  have h := Real.sqrt_pos_of_pos hp
  refine ⟨y/√(x^2+y^2),-x/√(x^2+y^2),?_,by ring⟩
  rw [div_pow,div_pow,← add_div,neg_sq,Real.sq_sqrt hp.le,add_comm (y^2),div_self hz]

private theorem l1 {u v : ℝ} (hu : u^2+v^2 = 1) : |u|+|v| ≤ √2 := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by norm_num)]
  nlinarith [sq_abs u,sq_abs v,sq_nonneg (|u|-|v|)]

/-- Lift the square to the face (1,X,Y). A normal perpendicular to the two
nonpeak points removes their relative coefficient, even when they coincide. -/
theorem lift_width [Fintype B] (hr : r ∈ widths (Fintype.card B)) : r/(2*√2) ∈ gains B := by
  classical
  obtain ⟨X,Y,hX,hY,hw⟩ := hr
  let e := Fintype.equivFin B
  let a : Fin 3 → Mask B := ![⟨fun _ => 1,by simp⟩,
    ⟨fun i => X (e i),fun i => by rw [abs_of_nonneg (hX _).1]; exact (hX _).2⟩,
    ⟨fun i => Y (e i),fun i => by rw [abs_of_nonneg (hY _).1]; exact (hY _).2⟩]
  refine ⟨a,fun i j k hij hik hjk y z _ _ => ?_⟩
  by_contra! small
  let t := r/(2*√2)
  have h0 : |1+y*1+z*1| ≤ t := small 0
  have hx : |X (e i)+y*X (e j)+z*X (e k)| ≤ t := small 1
  have hy : |Y (e i)+y*Y (e j)+z*Y (e k)| ≤ t := small 2
  have ht := (abs_nonneg _).trans h0
  obtain ⟨u,v,hu,hp⟩ := perpendicular (X (e j)-X (e k)) (Y (e j)-Y (e k))
  let P (b) := u*X b+v*Y b
  have he : P (e j) = P (e k) := by unfold P; linarith
  have herr (A : Vec (Fin (Fintype.card B))) (ha : |A (e k)| ≤ 1)
      (h : |A (e i)+y*A (e j)+z*A (e k)| ≤ t) :
      |(A (e i)+y*A (e j)+z*A (e k))-(1+y*1+z*1)*A (e k)| ≤ 2*t := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,two_mul]
    exact add_le_add h ((mul_le_of_le_one_right (abs_nonneg _) ha).trans h0)
  have bx := herr X (by rw [abs_of_nonneg (hX _).1]; exact (hX _).2) hx
  have by' := herr Y (by rw [abs_of_nonneg (hY _).1]; exact (hY _).2) hy
  have hd : |P (e i)-P (e k)| ≤ r := by
    have eq : P (e i)-P (e k) =
        u*((X (e i)+y*X (e j)+z*X (e k))-(1+y*1+z*1)*X (e k)) +
        v*((Y (e i)+y*Y (e j)+z*Y (e k))-(1+y*1+z*1)*Y (e k)) := by
      unfold P; linarith [congrArg (fun a => y*a) hp]
    rw [eq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left bx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left by' (abs_nonneg _))).trans ?_
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right (l1 hu) (by positivity : 0 ≤ 2*t)).trans ?_
    exact le_of_eq (by unfold t; field_simp)
  have hn := (abs_nonneg _).trans hd
  apply (lt_irrefl r)
  refine hw {e i,e j,e k} (by simp [e.injective.ne hij,e.injective.ne hik,e.injective.ne hjk]) u v hu r ?_
  intro b hb c hc
  change |P b-P c| ≤ r
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb hc
  rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    (try simp only [he,sub_self,abs_zero]) <;> (first | exact hn | exact hd | rwa [abs_sub_comm])

/-- Project the residual onto a unit normal, given zero tangential component. -/
private theorem normal_bound {u v x y d : ℝ} (hu : u^2+v^2 = 1) (ht : -v*x+u*y = 0)
    (hn : |u*x+v*y| ≤ d) : |x| ≤ d ∧ |y| ≤ d := by
  have hx : x = u*(u*x+v*y) := by linarith [congrArg (fun a => x*a) hu,congrArg (fun a => v*a) ht]
  have hy : y = v*(u*x+v*y) := by linarith [congrArg (fun a => y*a) hu,congrArg (fun a => u*a) ht]
  have bu : |u| ≤ 1 := by nlinarith [sq_abs u,sq_nonneg v]
  have bv : |v| ≤ 1 := by nlinarith [sq_abs v,sq_nonneg u]
  constructor
  · rw [hx,abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) bu).trans hn
  · rw [hy,abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) bv).trans hn

/-- Keep a largest face class. Cancel the peak row and the tangent *before*
normalization. This also handles zero columns without dividing by zero. -/
theorem project_gain [Fintype B] (hm : 3 * (m-1) < Fintype.card B) (hr : r ∈ gains B) :
    r/2 ∈ widths m := by
  classical
  obtain ⟨a,h⟩ := hr
  choose p _ peak using fun i => Finset.exists_max_image Finset.univ
    (fun l => |(a l).val i|) Finset.univ_nonempty
  obtain ⟨l,hl⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card p (n := m-1)
    (by rw [Fintype.card_fin]; exact hm)
  let S := Finset.univ.filter fun i => p i = l
  have hc : Fintype.card (Fin m) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]; change m-1 < S.card at hl; omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  let e : Fin m ↪ B := g.trans (Function.Embedding.subtype _)
  let A i := (a l).val (e i)
  have dom (i) (t) : |(a t).val (e i)| ≤ |A i| := by
    have hp : p (e i) = l := (Finset.mem_filter.mp (g i).property).2
    simpa only [hp,A] using peak (e i) t (Finset.mem_univ _)
  let Z t i := ((a t).val (e i) / A i + 1)/2
  have coord (t i) : Z t i ∈ Set.Icc (0:ℝ) 1 ∧ (a t).val (e i) = A i*(2*Z t i-1) := by
    by_cases h0 : A i = 0
    · have he : (a t).val (e i) = 0 := abs_nonpos_iff.mp (by simpa [h0] using dom i t)
      norm_num [Z,h0,he,Set.mem_Icc]
    · have hq := abs_le.mp (show |(a t).val (e i)/A i| ≤ 1 by
        rw [abs_div,div_le_iff₀ (abs_pos.mpr h0),one_mul]; exact dom i t)
      unfold Z
      exact ⟨⟨by linarith,by linarith⟩,by field_simp; ring⟩
  let X := Z (l.succAbove 0)
  let Y := Z (l.succAbove 1)
  refine ⟨X,Y,fun i => (coord _ i).1,fun i => (coord _ i).1,fun T hT u v hu d hd => ?_⟩
  let b i := A i * (-v*X i+u*Y i)
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk,y,z,hy,hz,hA,hb⟩ := cancel_two T hT A b
  obtain ⟨t,ht⟩ := h _ _ _ (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk) y z hy hz
  let R (Q : Vec (Fin m)) := A i*Q i + y*A j*Q j + z*A k*Q k
  have tang : -v*R X+u*R Y = 0 := by unfold b at hb; unfold R; linarith
  have bound (i) : |A i| ≤ 1 := (a l).property _
  have proj : |u*R X+v*R Y| ≤ d := by
    have h' := spread hA (bound i) (by rw [abs_mul]; exact mul_le_one₀ hy (abs_nonneg _) (bound j))
      (by rw [abs_mul]; exact mul_le_one₀ hz (abs_nonneg _) (bound k)) (hd i hi j hj)
      (hd i hi k hk) (hd j hj k hk)
    unfold R; convert h' using 2; ring
  have hR := normal_bound hu tang proj
  have hd' := (abs_nonneg _).trans proj
  by_contra! hle
  apply ht.not_ge
  by_cases he : t = l
  · rw [he]; change |A i+y*A j+z*A k| ≤ r; rw [hA,abs_zero]; linarith
  obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq he
  have hh : |R (Z (l.succAbove s))| ≤ d := by
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · exact hR.1
    · exact hR.2
  rw [(coord _ i).2,(coord _ j).2,(coord _ k).2]
  generalize Z (l.succAbove s) = Q at *
  rw [show A i*(2*Q i-1)+y*(A j*(2*Q j-1))+z*(A k*(2*Q k-1)) = 2*R Q by unfold R; linarith,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- The loss in the upper comparison is a factor two and a reduction to
ceil(N/3) points. The two comparisons use the same Euclidean strip width. -/
theorem strip_bridge [Fintype B] (hn : 7 ≤ Fintype.card B) :
    width (Fintype.card B) / (2*√2) ≤ gamma B ∧
    gamma B ≤ 2 * width ((Fintype.card B + 2)/3) := by
  have hp : 0 < (2:ℝ)*√2 := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    apply csSup_le (width_ne _)
    intro r hr
    exact (div_le_iff₀ hp).mp (le_csSup (gain_bdd (by omega : 3 ≤ Fintype.card B)) (lift_width hr))
  · apply csSup_le (gain_ne _)
    intro r hr
    have h := le_csSup (width_bdd (by omega : 3 ≤ (Fintype.card B + 2)/3)) (project_gain (by omega) hr)
    unfold width; linarith

/-- The strict cut is open: on each of finitely many ordered triples the
maximum of three response magnitudes attains a minimum on the closed square. -/
theorem Tests.lt_gamma [Fintype B] (hn : 3 ≤ Fintype.card B) {a : Fin 3 → Mask B}
    (h : Tests a r) : r < gamma B := by
  classical
  let I := {q : B × B × B // q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2}
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq (show 3 ≤ (Finset.univ : Finset B).card by simpa)
  obtain ⟨i,j,k,hij,hik,hjk,_⟩ := Finset.card_eq_three.mp ht
  let q₀ : I := ⟨(i,j,k),hij,hik,hjk⟩
  let U := Set.Icc (-1:ℝ) 1
  let f (q : I) (l : Fin 3) (w : ℝ × ℝ) :=
    |(a l).val q.val.1 + w.1*(a l).val q.val.2.1 + w.2*(a l).val q.val.2.2|
  let F (q : I) (w) := max (f q 0 w) (max (f q 1 w) (f q 2 w))
  have co (q : I) (l) : Continuous (f q l) := by unfold f; fun_prop
  have compact : IsCompact (U ×ˢ U) := isCompact_Icc.prod isCompact_Icc
  choose w hw low using fun q => compact.exists_isMinOn (f := F q)
    ⟨(0,0),by norm_num [U]⟩ ((co q 0).max ((co q 1).max (co q 2))).continuousOn
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ (fun q => F q (w q))
    ⟨q₀,Finset.mem_univ _⟩
  obtain ⟨l,hl⟩ := h _ _ _ q.property.1 q.property.2.1 q.property.2.2 _ _
    (abs_le.mpr (hw q).1) (abs_le.mpr (hw q).2)
  have hr : r < F q (w q) := by
    change r < f q l (w q) at hl
    unfold F; rw [lt_max_iff,lt_max_iff]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl|rfl|rfl <;> tauto
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  refine hs.trans_le (le_csSup (gain_bdd hn) ⟨a,?_⟩)
  intro i j k hij hik hjk y z hy hz
  let t : I := ⟨(i,j,k),hij,hik,hjk⟩
  have ht : s < F t (y,z) := hs'.trans_le ((hq t (Finset.mem_univ _)).trans
    (low t (show (y,z) ∈ U ×ˢ U from ⟨abs_le.mp hy,abs_le.mp hz⟩)))
  unfold F at ht; rw [lt_max_iff,lt_max_iff] at ht
  rcases ht with h0|h1|h2
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩

/-- The cut controls deterministic adaptive three-call testing on a flat fiber. -/
theorem critical_precision {F D C : Type} [Fintype F] [Fintype D] {w : Trial F D C}
    {H : Submodule ℝ (Vec D)} (hw : w.Regular) (hf : w.monitor.Fiber w.ε H)
    (hr : 0 < Module.finrank ℝ H) (hm : w.margin ≤ w.gain*w.ε) (hs : w.s = 3)
    (hn : 3 ≤ Fintype.card w.Branch) {η : ℝ} (he : 0 ≤ η) :
    let δ := η / (w.margin / w.gain)
    (2*δ < gamma w.Branch → Can w.report w.Bad 1 0 3 η) ∧
    (Can w.report w.Bad 1 0 3 η → δ < gamma w.Branch) := by
  intro δ
  constructor
  · intro h
    obtain ⟨r,⟨a,ha⟩,hlt⟩ := exists_lt_of_lt_csSup (gain_ne _) h
    have shell := network_shell hw hf hr (by omega) hm
    rw [hs] at shell
    rw [show 2*δ = 2*η/(w.margin/w.gain) from (mul_div_assoc ..).symm] at hlt
    exact ha.can hn shell ((div_lt_iff₀ shell.positive).mp hlt).le
      ((div_nonneg (by positivity) shell.positive.le).trans hlt.le)
  · intro h
    obtain ⟨a,ha⟩ := frozen_tests hw hf hr hm hs.ge he h
    exact ha.lt_gamma hn

end
end WhiteBox.Robust
