import Pure.ObjectiveSimplex

namespace ObjectiveTransport.Simplex
open Finset
noncomputable section
variable {n m : ℕ} {e : ℝ} {p q : Vec n}

theorem coord (h : p ∈ simplex n) (i : Fin n) : p i ≤ 1 :=
  (single_le_sum (fun j _ => h.1 j) (mem_univ i)).trans h.2

theorem Row.valid (w : Row n) : w.laws ⊆ cube n := by
  rintro _ ⟨a,b,ha,hb,sum,rfl⟩
  have t {x y : ℝ} (l : x ∈ Set.Icc (0:ℝ) 1) (r : y ∈ Set.Icc (0:ℝ) 1) :
      a*x+b*y ∈ Set.Icc (0:ℝ) 1 := ⟨add_nonneg (mul_nonneg ha l.1) (mul_nonneg hb r.1),
        by linarith [mul_le_of_le_one_right ha l.2,mul_le_of_le_one_right hb r.2]⟩
  exact ⟨fun i => t (w.left.1 i) (w.right.1 i), t w.left.2 w.right.2⟩

theorem Row.image (w : Row n) (p : Vec n) : (fun z => pred z p) '' w.laws =
    Set.Icc (min (pred w.a p) (pred w.b p)) (max (pred w.a p) (pred w.b p)) := by
  let f : Law n →ₗ[ℝ] ℝ :=
    { toFun := fun z => pred z p
      map_add' := by
        intro a b; simp only [pred,Prod.fst_add,Prod.snd_add,Pi.add_apply]
        rw [add_add_add_comm (a.2),← sum_add_distrib]; congr 1; apply sum_congr rfl; intros; ring
      map_smul' := by
        intro r a; change r*a.2 + ∑ i, (r*a.1 i-r*a.2)*p i = r*(a.2+∑ i, (a.1 i-a.2)*p i)
        rw [mul_add,Finset.mul_sum]; congr 1; apply sum_congr rfl; intros; ring }
  exact (image_segment ℝ f.toAffineMap w.a w.b).trans (segment_eq_Icc' _ _)

theorem Row.exact (w : Row n) (p : Vec n) : w.fits p ↔
    min (pred w.a p) (pred w.b p) ≤ w.y ∧ w.y ≤ max (pred w.a p) (pred w.b p) := by
  change w.y ∈ (fun z => pred z p) '' w.laws ↔ _
  rw [w.image]; rfl

theorem pred_sub (z : Law n) (p q : Vec n) :
    pred z q - pred z p = ∑ i, (z.1 i-z.2)*(q i-p i) := by
  simp only [pred,add_sub_add_left_eq_sub,mul_sub,sum_sub_distrib]

theorem estimate {u v : Vec n} (b : ∀ i, |u i| ≤ 1) :
    |∑ i, u i*v i| ≤ ∑ i, |v i| := by
  apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro i _; rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (b i)

theorem Row.move {r : ℝ} {w : Row n} (h : w.away e p)
    (near : ∑ i, |q i-p i| ≤ r) : w.away (e-r) q := by
  intro z hz
  have b (i) : |z.1 i-z.2| ≤ 1 := by
    obtain ⟨a,b⟩ := (w.valid hz).1 i; obtain ⟨c,d⟩ := (w.valid hz).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have m : |pred z q-pred z p| ≤ r := by rw [pred_sub]; exact (estimate (v := q-p) b).trans near
  linarith [h z hz,abs_sub_le (pred z p) (pred z q) w.y,abs_sub_comm (pred z p) (pred z q)]

theorem mesh (pm : 0 < m) (hn : 4*(n:ℝ) ≤ (m:ℝ)*e) :
    ∃ S : Finset (Vec n), S.card ≤ (m+1)^n ∧ (∀ p ∈ S, p ∈ simplex n) ∧
    ∀ q ∈ simplex n, ∃ p ∈ S, ∑ i, |q i-p i| ≤ e/4 := by
  classical
  have pos : (0:ℝ) < m := by exact_mod_cast pm
  let f (j : Fin n → Fin (m+1)) : Vec n := fun i => (j i).val/(m:ℝ)
  refine ⟨(univ.image f).filter (· ∈ simplex n),(card_filter_le _ _).trans (card_image_le.trans
    (by simp)),fun _ hp => (mem_filter.mp hp).2,fun q hq => ?_⟩
  have le (i) := Nat.floor_le (mul_nonneg pos.le (hq.1 i))
  have hi (i) : ⌊(m:ℝ)*q i⌋₊ ≤ m := by exact_mod_cast (le i).trans (mul_le_of_le_one_right pos.le (coord hq i))
  let j (i) : Fin (m+1) := ⟨_,Nat.lt_succ_of_le (hi i)⟩
  have low (i) : f j i ≤ q i := (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact le i)
  refine ⟨f j,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),fun i => by unfold f; positivity,
    (sum_le_sum (fun i _ => low i)).trans hq.2⟩,?_⟩
  have each (i) : |q i-f j i| ≤ 1/m := by
    rw [abs_of_nonneg (sub_nonneg.mpr (low i))]; unfold f j; dsimp; field_simp; linarith [Nat.lt_floor_add_one (q i*(m:ℝ))]
  apply (sum_le_sum (s := univ) (fun i _ => each i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp; linarith

theorem count_le {k : ℕ} (h : ∀ {X : Type} [Fintype X] (f : X → Row n), MarginAt f e →
    ∃ I : Finset X, I.card ≤ k ∧ ¬ FitsPanel f I) : ∀ j ∈ needs n e, j ≤ k := by
  rintro j ⟨X,fin,f,m,sm⟩
  obtain ⟨I,b,fail⟩ := h f m
  exact le_of_not_gt fun lt => fail (sm I (b.trans_lt lt))

theorem meshSize (n : ℕ) (he : 0 < e) : ∃ m : ℕ, 0 < m ∧ 4*(n:ℝ) ≤ (m:ℝ)*e := by
  obtain ⟨m,h⟩ := exists_nat_gt (4*(n:ℝ)/e)
  exact ⟨m,by exact_mod_cast (show (0:ℝ)<m from lt_of_le_of_lt (by positivity) h),((div_lt_iff₀ he).mp h).le⟩

theorem bounded (n : ℕ) (he : 0 < e) : BddAbove (needs n e) := by
  classical
  obtain ⟨m,pm,hm⟩ := meshSize n he
  obtain ⟨S,b,valid,cover⟩ := mesh pm hm
  refine ⟨(m+1)^n,count_le ?_⟩
  intro X _ f m
  choose g hg using fun p : ↥S => m p (valid _ p.property)
  refine ⟨univ.image g,card_image_le.trans (by simpa using b),?_⟩
  rintro ⟨q,hq,fit⟩
  obtain ⟨p,hp,near⟩ := cover q hq
  obtain ⟨z,hz,eq⟩ := fit _ (mem_image_of_mem g (mem_univ ⟨p,hp⟩))
  have t := Row.move (hg ⟨p,hp⟩) near z hz
  rw [eq,sub_self,abs_zero] at t; linarith

#print axioms bounded
end
end ObjectiveTransport.Simplex
