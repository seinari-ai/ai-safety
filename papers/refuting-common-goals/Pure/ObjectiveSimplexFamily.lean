import Pure.ObjectiveSimplexGrid
import Pure.ObjectiveTraceFamily

/-! A long trace slice times k independent copies of a square-trace shell.
A zero normal difference would have trace equal to a sum of nonnegative
squares across all short coordinates and all real embeddings. -/
namespace ObjectiveTransport.Simplex
open NumberField Module Finset Triple.TraceGrid
open scoped Classical
noncomputable section
namespace Trace
variable {k : ℕ} {K I : Type} [CommRing K] [Fintype I] (σ : I → K →+* ℝ) (o : I)

def delta (x x' : K) (y y' : Fin k → K) := x'-x-∑ j, y j*(y' j-y j)

theorem nonzero (inj : Function.Injective (σ o)) {x x' : K} {y y' : Fin k → K}
    (hx : tr σ x = tr σ x') (hy : ∀ j, tr σ ((y j)^2) = tr σ ((y' j)^2))
    (ne : (x,y) ≠ (x',y')) : delta x x' y y' ≠ 0 := by
  intro hz
  let sq (i : I) (j : Fin k) := (σ i (y' j)-σ i (y j))^2
  have eq (i : I) : ∑ j, sq i j = (∑ j, (σ i ((y' j)^2)-σ i ((y j)^2))) -
      2*(σ i x'-σ i x) := by
    have h := congrArg (σ i) hz
    simp only [delta,map_sub,map_sum,map_mul,map_zero,sub_eq_zero] at h
    rw [h,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [sq,map_pow]; ring
  have zero : ∑ i, ∑ j, sq i j = 0 := by
    simp_rw [eq]; rw [sum_sub_distrib,sum_comm,← mul_sum,sum_sub_distrib]
    simp_rw [sum_sub_distrib]
    unfold tr at hx hy
    simp_rw [hy,hx,sub_self]; simp
  have yy : y = y' := by
    ext j
    have bound := (single_le_sum (f := sq o) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ l, sq i l) (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ o))
    rw [zero] at bound
    exact (inj (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _))))).symm
  subst y'; simp [delta] at hz
  exact ne (by rw [sub_eq_zero.mp hz])

private def scale (k : ℕ) (M : ℝ) := 4*((k:ℝ)+2)*M^2

private theorem separation {M : ℝ} (pos : 0 < M) (norm : ∀ z : K, z ≠ 0 → 1 ≤ ∏ i, |σ i z|)
    {x x' : K} {y y' : Fin k → K} (hx : ∀ i, |σ i x| ≤ M^2) (hx' : ∀ i, |σ i x'| ≤ M^2)
    (hy : ∀ j i, |σ i (y j)| ≤ M) (hy' : ∀ j i, |σ i (y' j)| ≤ M)
    (nz : delta x x' y y' ≠ 0) :
    1/(scale k M)^Fintype.card I ≤ |σ o (delta x x' y y')/scale k M| := by
  let z := delta x x' y y'
  have cap (i : I) : |σ i z| ≤ scale k M := by
    simp only [z,delta,map_sub,map_sum,map_mul]
    refine (abs_sub ..).trans ?_
    have bd : |∑ j, σ i (y j)*(σ i (y' j) - σ i (y j))| ≤ (k:ℝ)*(M*(M+M)) := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      simpa using sum_le_card_nsmul univ (fun j => |σ i (y j)*(σ i (y' j) - σ i (y j))|)
        (M*(M+M)) (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hy j i) ((abs_sub ..).trans (add_le_add (hy' j i) (hy j i)))
            (abs_nonneg _) pos.le)
    unfold scale
    linarith [(abs_sub ..).trans (add_le_add (hx' i) (hx i)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg M),sq_nonneg M]
  have est := prod_le_prod (s := univ.erase o) (f := fun i => |σ i z|)
    (g := fun _ => scale k M) (fun _ _ => abs_nonneg _) (fun i _ => cap i)
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ] at est
  have h := norm z nz
  rw [← prod_erase_mul _ _ (mem_univ o)] at h
  have sep := h.trans (mul_le_mul_of_nonneg_right est (abs_nonneg _))
  have card : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨o⟩
  have pd : 0 < scale k M := by unfold scale; positivity
  rw [abs_div,abs_of_pos pd,div_le_div_iff₀ (by positivity) pd]
  have pw : (scale k M)^Fintype.card I = (scale k M)^(Fintype.card I-1) * scale k M :=
    by rw [← pow_succ,Nat.sub_add_cancel card]
  rw [pw]; linarith only [mul_le_mul_of_nonneg_right sep pd.le]

private theorem panel (k : ℕ) {M : ℝ} (hm : 1 ≤ M) (inj : Function.Injective (σ o))
    (norm : ∀ z : K, z ≠ 0 → 1 ≤ ∏ i, |σ i z|) (X Y : Finset K)
    (bx : ∀ x ∈ X, ∀ i, |σ i x| ≤ M^2) (by' : ∀ y ∈ Y, ∀ i, |σ i y| ≤ M)
    (tx : ∀ x ∈ X, ∀ x' ∈ X, tr σ x = tr σ x')
    (ty : ∀ y ∈ Y, ∀ y' ∈ Y, tr σ (y^2) = tr σ (y'^2))
    (e : ℝ) (he : 0 < e) (small : 8*((k:ℝ)+2)*e ≤ 1/(scale k M)^Fintype.card I) :
    X.card*Y.card^k ≤ worst (k+1) e := by
  let A := ↥X × (Fin k → ↥Y)
  let p (a : A) : Vec (k+1) := Fin.cons ((σ o a.1+M^2)/scale k M)
    (fun j => (σ o (a.2 j)+M)*M/scale k M)
  have pos : 0 < M := by linarith
  have pd : 0 < scale k M := by unfold scale; positivity
  have big : 1 ≤ (scale k M)^Fintype.card I := by
    apply one_le_pow₀; unfold scale; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg M)]
  have se : e ≤ 1/4 := by
    nlinarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) big, Nat.cast_nonneg (α := ℝ) k]
  have card : Fintype.card A = X.card*Y.card^k := by simp [A]
  rw [← card]; refine grid_lower he se p ?_ ?_ ?_
  · intro a
    have h (i) : 0 ≤ p a i ∧ p a i ≤ 2*M^2/scale k M := by
      cases i using Fin.cases with
      | zero =>
        simp only [p,Fin.cons_zero]
        obtain ⟨l,u⟩ := abs_le.mp (bx _ a.1.property o)
        exact ⟨div_nonneg (by linarith) pd.le, div_le_div_of_nonneg_right (by linarith) pd.le⟩
      | succ j =>
        simp only [p,Fin.cons_succ]
        obtain ⟨l,u⟩ := abs_le.mp (by' _ (a.2 j).property o)
        exact ⟨div_nonneg (mul_nonneg (by linarith) pos.le) pd.le,
          div_le_div_of_nonneg_right (by nlinarith) pd.le⟩
    refine ⟨fun i => (h i).1, (sum_le_card_nsmul univ (p a) _ (fun i _ => (h i).2)).trans ?_⟩
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ pd]
    unfold scale; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg M)]
  · intro f
    refine ⟨((f 0).1, fun j => (f j.succ).2 j),?_⟩
    intro i; cases i using Fin.cases <;> simp [p]
  · intro a
    let u : Vec (k+1) := Fin.cons 1 (fun j => -σ o (a.2 j)/M)
    refine ⟨u,?_,fun b ne => ?_⟩
    · intro i; cases i using Fin.cases with
      | zero => simp [u]
      | succ j =>
        simp only [u,Fin.cons_succ,abs_div,abs_neg,abs_of_pos pos]
        exact (div_le_one pos).mpr (by' _ (a.2 j).property o)
    let y (z : A) (j : Fin k) : K := z.2 j
    have nz := nonzero σ o inj (tx _ a.1.property _ b.1.property)
      (y := y a) (y' := y b) (fun j => ty _ (a.2 j).property _ (b.2 j).property) (by
        intro eq; apply ne; obtain ⟨l,r⟩ := Prod.mk.inj eq
        exact Prod.ext (Subtype.ext l) (funext fun j => Subtype.ext (congrFun r j)))
    have sep := separation σ o pos norm (bx _ a.1.property) (bx _ b.1.property)
      (fun j => by' _ (a.2 j).property) (fun j => by' _ (b.2 j).property) nz
    have eq : ∑ i, u i*(p b i-p a i) = σ o (delta a.1 b.1 (y a) (y b))/scale k M := by
      rw [Fin.sum_univ_succ]
      simp only [p,u,Fin.cons_zero,Fin.cons_succ,one_mul,delta,map_sub,map_sum,map_mul,y]
      rw [sub_div,Finset.sum_div,sub_eq_add_neg _ (∑ j, σ o (a.2 j) * (σ o (b.2 j)-σ o (a.2 j)) / scale k M),← sum_neg_distrib]
      congr 1
      · ring
      · refine sum_congr rfl fun j _ => ?_; field_simp; ring
    rw [eq]; push_cast; rw [add_assoc,one_add_one_eq_two]; exact small.trans sep

/-- A factor k+2 in the side pays both the sum over the k short axes
and the guard radius in `grid_lower`. -/
private theorem margin {M R e : ℝ} {d : ℕ} (hd : 0 < d) (hm : 0 < M) (he : 0 < e)
    (hR : ((k:ℝ)+2)*M ≤ R) (small : 24*e ≤ 1/(4*R^2)^d) :
    8*((k:ℝ)+2)*e ≤ 1/(scale k M)^d := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hs : 0 < scale k M := by unfold scale; positivity
  have h : ((k:ℝ)+2)*scale k M ≤ 4*R^2 := by
    unfold scale; linarith only [pow_le_pow_left₀ (by positivity) hR 2]
  have le : ((k:ℝ)+2)*(scale k M)^d ≤ (4*R^2)^d := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h d)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hd.ne')
      (by positivity)
  rw [le_div_iff₀ (by positivity)] at small ⊢
  calc
    _ = 8*e*(((k:ℝ)+2)*(scale k M)^d) := by ring
    _ ≤ 24*e*(4*R^2)^d := mul_le_mul (by linarith) le (by positivity) (by positivity)
    _ ≤ _ := small

end Trace

/-- Each short axis costs a factor m² to select its square-trace shell.
The long axis has m^(2d) choices before taking its trace slice. -/
theorem family (k : ℕ) : ∀ D : ℕ, ∃ d C : ℕ, D ≤ d ∧ 0 < C ∧ ∀ m : ℕ, 0 < m →
    ∀ e : ℝ, 0 < e → 24*e ≤ 1/(4*((C:ℝ)*m)^2)^d →
    m^((k+2)*d-2*(k+1)) ≤ C*worst (k+1) e := by
  intro D
  obtain ⟨K,hK,nK,rK,degree⟩ := fields (D+2)
  obtain ⟨B,H,hB,products⟩ := traceProduct K k (by omega)
  let C := (k+2)*B + H
  refine ⟨finrank ℚ K,C,by omega,by unfold C; positivity,fun m hm e he small => ?_⟩
  obtain ⟨X,Z,bx,by',tx,tz,count⟩ := products m hm
  have card : Fintype.card (Emb K) = finrank ℚ K := AlgHom.card ℚ K ℂ
  obtain ⟨o⟩ : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; omega)
  have hm' : 1 ≤ ((B*m : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hB hm
  refine count.trans (Nat.mul_le_mul (show H ≤ C by unfold C; omega) ?_)
  refine Trace.panel (realMap K) o k hm' (realMap_inj K o) (intNorm K) X Z bx by' tx tz e he ?_
  rw [card]; apply Trace.margin (by omega) (by linarith) he _ small
  rw [Nat.cast_mul,← mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right m (show (k+2)*B ≤ C by unfold C; omega)

#print axioms family
end
end ObjectiveTransport.Simplex
