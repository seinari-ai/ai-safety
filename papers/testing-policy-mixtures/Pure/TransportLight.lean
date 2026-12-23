import Pure.TransportClockGap

/-! Light bins: signed uniform deviation for adaptively selected exposures.
A product of geometric weights prices the entire rounded exposure simplex. -/
namespace TransportGame.Pool.Crossing
open Finset Real
open scoped Classical
noncomputable section
variable {D G U : Type} [Fintype D] [Fintype G] [Fintype U] {p s T z : ℝ}

private theorem decay {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ j : Fin n, exp (-(16+1/(65536*a) + a*j.val)) ≤ 1 := by
  have big : 65536 ≤ exp 16 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 16
    rw [← exp_nat_mul] at h; norm_num at h; exact h
  have b : exp (-(16+1/(65536*a))) + exp (-a) ≤ 1 := by
    rw [exp_neg,exp_neg]
    have v := one_div_le_one_div_of_le (show 0 < a+1 by positivity) (add_one_le_exp a)
    have hu : 1/a+1 ≤ exp (16+1/(65536*a)) := by
      rw [exp_add]; refine le_trans ?_ (mul_le_mul big (add_one_le_exp _) (by positivity) (exp_pos _).le)
      field_simp; linarith
    have u := one_div_le_one_div_of_le (by positivity) hu
    rw [← one_div,← one_div (exp a)]; refine (add_le_add u v).trans_eq ?_; field_simp; ring
  have e (j : ℕ) : exp (-(16+1/(65536*a)+a*j)) ≤ exp (-(a*j)) - exp (-(a*(j+1))) := by
    have f := mul_le_mul_of_nonneg_right b (exp_pos (-(a*j))).le
    rw [add_mul,← exp_add,← exp_add,one_mul] at f
    rw [show -(16+1/(65536*a)+a*j) = -(16+1/(65536*a))+-(a*j) by ring,show -(a*(j+1)) = -a+-(a*j) by ring]; linarith
  have h (m : ℕ) : (∑ j ∈ range m, exp (-(16+1/(65536*a)+a*j))) ≤ 1-exp (-(a*m)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,Nat.cast_succ]; linarith only [e m,ih]
  exact (Fin.sum_univ_eq_sum_range (f:=fun j => exp (-(16+1/(65536*a)+a*j))) n).trans_le
    ((h n).trans (sub_le_self _ (exp_pos _).le))

abbrev Grid (G : Type) (T : ℝ) := G → Fin (⌊T⌋₊+1)

def rounded (G : Type) [Fintype G] (T : ℝ) : Finset (Grid G T) :=
  univ.filter fun n => ∑ i, ((n i).val:ℝ) ≤ T

theorem rounded_size [Nonempty G] (hT : 0 < T) :
    ((rounded G T).card:ℝ) ≤ exp (16*Fintype.card G+√(Fintype.card G*T)/128) := by
  let K : ℝ := Fintype.card G
  have kp : 0 < K := by unfold K; exact_mod_cast Fintype.card_pos (α:=G)
  let a := √K/(256*√T)
  have ap : 0 < a := by unfold a; positivity
  let f := fun (_ : G) (j : Fin (⌊T⌋₊+1)) => exp (-(16+1/(65536*a)+a*j.val))
  have price (n : Grid G T) (hn : n ∈ rounded G T) : exp (-(16*K+√(K*T)/128)) ≤ ∏ i, f i (n i) := by
    unfold f; rw [← exp_sum,exp_le_exp,sum_neg_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    have h := mul_le_mul_of_nonneg_left (mem_filter.mp hn).2 ap.le
    have e : K*(16+1/(65536*a))+a*T = 16*K+√(K*T)/128 := by
      rw [sqrt_mul kp.le]; unfold a; field_simp
      nlinarith [congrArg (fun x : ℝ => T*x) (sq_sqrt kp.le),congrArg (fun x : ℝ => K*x) (sq_sqrt hT.le)]
    change _ ≤ -(K*(16+1/(65536*a))+_); linarith only [h,e]
  have b := sum_le_sum price
  have all := b.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun n _ _ => prod_nonneg fun i _ => (exp_pos _).le))
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,← Fintype.prod_sum f] at all
  have z : ∏ i, ∑ j, f i j ≤ 1 := prod_le_one (fun i _ => sum_nonneg fun j _ => (exp_pos _).le) (fun _ _ => decay ap _)
  simpa [K] using (div_le_iff₀ (exp_pos _)).mp (all.trans z)

private theorem absorb (hp : p ∈ Set.Icc (0:ℝ) 1) (N V : ℕ) (light : p*V ≤ 1) :
    min ((p*((N:ℝ)-V))^2) 1 ≤ 256*(clockArea N V p+p) := by
  let x := 2*p*|(N:ℝ)-V|
  have pp := hp.1
  have xp : 0 ≤ x := by unfold x; positivity
  have r : √(2*p*V) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h : x^2 ≤ 32*(1+√(2*p*V)+x)*(4*(clockArea N V p+p)) := clock_bin hp N V
  have u := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by positivity)
  have a := nonneg_of_mul_nonneg_right u (by norm_num : (0:ℝ)<4)
  have b := h.trans (mul_le_mul_of_nonneg_right (show 32*(1+√(2*p*V)+x) ≤ 32*(3+x) by linarith) u)
  rcases le_total x 2 with l|l
  · apply (min_le_left _ _).trans
    have e : x^2 = 4*(p*((N:ℝ)-V))^2 := by unfold x; rw [mul_pow,sq_abs]; ring
    linarith only [e,b,mul_le_mul_of_nonneg_right l a,a]
  · apply (min_le_right _ _).trans
    apply le_of_mul_le_mul_left _ (show 0 < 3+x by positivity)
    nlinarith only [l,b,mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ x+1 by positivity)]

private theorem trial_abs (hp : p ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) : |trial n k p| ≤ 1 := by
  have h (m : ℕ) : iid (bit p) m ∈ stdSimplex ℝ (Word m) := joint_mem fun _ => valid hp
  rw [abs_le]; constructor
  · simpa only [avg_const (h n),avg_const (h k),trial] using (avg_le (h n) fun i => avg_le (h k) fun j =>
      show -1 ≤ cmp (count i) (count j) by unfold cmp; split_ifs <;> norm_num)
  · simpa only [avg_const (h n),avg_const (h k),trial] using (avg_le (h n) fun i => avg_le (h k) fun j =>
      show cmp (count i) (count j) ≤ 1 by unfold cmp; split_ifs <;> norm_num)

theorem area_step (hp : p ∈ Set.Icc (0:ℝ) 1) (V N M : ℕ) (ord : M ≤ N) :
    |clockArea N V p - clockArea M V p| ≤ p*((N:ℝ)-M) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ord
  rw [clockArea,clockArea,← mul_sub,sub_sub_sub_cancel_right,telescoping,abs_mul,abs_of_nonneg hp.1,
    Nat.cast_add,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ hp.1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=range k) fun j _ => trial_abs hp (M+j) V

def slot (s : ℝ) (P : G → D → ℝ) (m : G → ℝ) (i : D) := ⌊s*∑ g, P g i*m g⌋₊

def deficit (η p : ℝ) (V : D → ℕ) (A : D → U → ℕ → ℝ) (x : D → U) (N : D → ℕ) :=
  ∑ i, if p*V i ≤ 1 then (η-η^2/2)*clockArea (N i) (V i) p - η*A i (x i) (N i) else 0

variable {η : ℝ}

theorem weight_bounds (hη : η ∈ Set.Icc (-(1/2):ℝ) 1) : |η| ≤ 1 ∧ |η-η^2/2| ≤ 1 := by
  obtain ⟨l,r⟩ := hη
  have a : |η| ≤ 1 := abs_le.mpr ⟨by linarith,r⟩
  exact ⟨a,abs_le.mpr ⟨by nlinarith [sq_abs η,abs_nonneg η],by nlinarith⟩⟩

variable {w : D → U → ℝ} {V : D → ℕ} {A : D → U → ℕ → ℝ} {P : G → D → ℝ}

theorem slot_cap (hs : 1 ≤ s) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    {m : G → ℝ} (hm : ∀ g, 0 ≤ m g) (cap : ∑ g, m g ≤ T) (i : D) : slot s P m i ≤ ⌊s*T⌋₊ := by
  apply Nat.floor_mono; apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply le_trans _ cap; refine sum_le_sum fun g _ => mul_le_of_le_one_left (hm g) ?_
  exact (single_le_sum (s:=univ) (fun j _ => (hP g).1 j) (mem_univ i)).trans_eq (hP g).2

private theorem grid_cost (hs : 1 ≤ s) (hp : p=1/(2*s)) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    {m : G → ℝ} (hm : ∀ g, 0 ≤ m g) :
    let n := fun g => (⌊m g⌋₊:ℝ)
    (∀ i, slot s P n i ≤ slot s P m i) ∧
    p*(∑ i, ((slot s P m i:ℝ)-slot s P n i)) ≤ (Fintype.card G:ℝ)+Fintype.card D*p := by
  intro n
  have sp : 0 < s := by linarith
  have pp : 0 < p := by rw [hp]; positivity
  have le (g : G) : n g ≤ m g := Nat.floor_le (hm g)
  constructor
  · intro i; apply Nat.floor_mono; apply mul_le_mul_of_nonneg_left _ sp.le
    exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (le _) ((hP g).1 i)
  have b (i : D) : (slot s P m i:ℝ)-slot s P n i ≤ s*(∑ g, P g i)+1 := by
    have u := Nat.floor_le (mul_nonneg sp.le (sum_nonneg (s:=univ) fun g _ => mul_nonneg ((hP g).1 i) (hm g)))
    have l := Nat.lt_floor_add_one (s*∑ g, P g i*n g)
    have r : (∑ g, P g i*m g) - ∑ g, P g i*n g ≤ ∑ g, P g i := by
      rw [← sum_sub_distrib]; refine sum_le_sum fun g _ => ?_
      rw [← mul_sub]; exact mul_le_of_le_one_right ((hP g).1 i) (by unfold n; linarith [Nat.lt_floor_add_one (m g)])
    unfold slot; linarith only [u,l,mul_le_mul_of_nonneg_left r sp.le]
  have h := sum_le_sum (s:=univ) fun i _ => b i
  rw [sum_add_distrib,← mul_sum,sum_comm (f:=fun i g => P g i)] at h
  simp only [(hP _).2,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have ps : p*s = 1/2 := by rw [hp]; field_simp
  linarith only [mul_le_mul_of_nonneg_left h pp.le,congrArg (fun x : ℝ => x*Fintype.card G) ps,
    Nat.cast_nonneg (α:=ℝ) (Fintype.card G)]

omit [Fintype U] in
private theorem rounded_error (hη : η ∈ Set.Icc (-(1/2):ℝ) 1) (hs : 1 ≤ s) (hp : p=1/(2*s)) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (lip : ∀ i x N M, |A i x N-A i x M| ≤ p*|(N:ℝ)-M|)
    {m : G → ℝ} (hm : ∀ g, 0 ≤ m g) (x : D → U) (V : D → ℕ) :
    deficit η p V A x (slot s P m) ≤ deficit η p V A x (slot s P (fun g => ⌊m g⌋₊)) +
      2*((Fintype.card G:ℝ)+Fintype.card D*p) := by
  have sp : 0 < s := by linarith
  have pp : p ∈ Set.Icc (0:ℝ) 1 := by rw [hp]; exact ⟨by positivity,by rw [div_le_iff₀ (by positivity : 0<2*s)]; linarith⟩
  obtain ⟨ord,cost⟩ := grid_cost hs hp hP hm
  apply sub_le_iff_le_add'.mp
  apply le_trans _ (mul_le_mul_of_nonneg_left cost (show (0:ℝ) ≤ 2 by norm_num))
  rw [deficit,deficit,← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let N := slot s P m i
  let M := slot s P (fun g => ⌊m g⌋₊) i
  have nn : 0 ≤ (N:ℝ)-M := sub_nonneg.mpr (by exact_mod_cast ord i)
  have e := lip i (x i) N M; rw [abs_of_nonneg nn] at e
  split
  · rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
    obtain ⟨a,b⟩ := weight_bounds hη
    have bound {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ p*((N:ℝ)-M)) : |u*v| ≤ p*((N:ℝ)-M) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg v) hu).trans hv
    linarith only [(abs_le.mp (bound b (area_step pp (V i) N M (ord i)))).2,(abs_le.mp (bound a e)).1]
  · linarith only [mul_nonneg pp.1 nn]

private def θ : ℝ := 1/65536

def LightMGF (w : D → U → ℝ) (A : D → U → ℕ → ℝ) (V : D → ℕ) (p s T : ℝ) :=
  ∀ i N, N ≤ ⌊s*T⌋₊ → p*V i ≤ 1 → ∀ t : ℝ, |t| ≤ 1/64 →
    avg (w i) (fun x => exp (t*(A i x N-clockArea N (V i) p))) ≤ exp (128*t^2*min ((p*((N:ℝ)-V i))^2) 1)

variable [DecidableEq D]

private theorem fixed_mgf (hη : η ∈ Set.Icc (-(1/2):ℝ) 1) (hw : ∀ i, w i ∈ stdSimplex ℝ U) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (mgf : LightMGF w A V p s T) {N : D → ℕ} (cap : ∀ i, N i ≤ ⌊s*T⌋₊) :
    avg (joint w) (fun x => exp (θ*deficit η p V A x N)) ≤ exp ((Fintype.card D:ℝ)*(θ*p/2)) := by
  let f (i : D) (x : U) := if p*V i ≤ 1 then (η-η^2/2)*clockArea (N i) (V i) p - η*A i x (N i) else 0
  have base (i : D) : avg (w i) (fun x => exp (θ*f i x)) ≤ exp (θ*p/2) := by
    by_cases l : p*V i ≤ 1
    · let y := clockArea (N i) (V i) p
      have h (x : U) : exp (θ*f i x) = exp (-(θ*η^2*y/2))*exp ((-θ*η)*(A i x (N i)-y)) := by
        rw [← exp_add]; congr 1; simp only [f,l,if_true,y]; ring
      simp_rw [h]; rw [avg_scale]
      have absη := (weight_bounds hη).1
      have ht : |-θ*η| ≤ 1/64 := by
        rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num [θ] : 0 ≤ θ)]
        unfold θ; linarith
      apply le_trans (mul_le_mul_of_nonneg_left (mgf i (N i) (cap i) l (-θ*η) ht) (exp_pos _).le)
      rw [← exp_add,exp_le_exp]; unfold θ y; linarith only [mul_le_mul_of_nonneg_left (absorb hp (N i) (V i) l) (sq_nonneg η),
        mul_le_of_le_one_left hp.1 (show η^2 ≤ 1 by nlinarith [sq_abs η,abs_nonneg η])]
    · simp only [f,l,if_false,mul_zero,exp_zero,avg_const (hw i)]
      exact one_le_exp_iff.mpr (by unfold θ; have := hp.1; positivity)
  have e (x : D → U) : exp (θ*deficit η p V A x N) = ∏ i, exp (θ*f i (x i)) := by rw [deficit,mul_sum,exp_sum]
  simp_rw [e]; rw [independent w (fun i x => exp (θ*f i x))]
  refine (prod_le_prod (fun i _ => sum_nonneg fun j _ => mul_nonneg ((hw i).1 j) (exp_pos _).le) (fun i _ => base i)).trans_eq ?_
  rw [prod_const,card_univ,← exp_nat_mul]

/-- The selector can depend on the entire observed product tape. -/
theorem light_mgf [Nonempty G] (hη : η ∈ Set.Icc (-(1/2):ℝ) 1) (hw : ∀ i, w i ∈ stdSimplex ℝ U) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (hs : 1 ≤ s) (hp : p=1/(2*s)) (hT : (Fintype.card G:ℝ) ≤ T)
    (lip : ∀ i x N M, |A i x N-A i x M| ≤ p*|(N:ℝ)-M|) (mgf : LightMGF w A V p s T)
    (m : (D → U) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g ≤ T) :
    avg (joint w) (fun x => exp (1/65536*deficit η p V A x (slot s P (m x)))) ≤
      exp (1/65536*(512*√(Fintype.card G*T)+1048578*Fintype.card G+5/2*Fintype.card D*p)) := by
  let K : ℝ := Fintype.card G
  let d : ℝ := Fintype.card D
  let B := √(K*T)
  have kp : 0 < K := by unfold K; exact_mod_cast Fintype.card_pos (α:=G)
  have tp := kp.trans_le hT
  have sp : 0 < s := by linarith
  have pp : p ∈ Set.Icc (0:ℝ) 1 := by rw [hp]; exact ⟨by positivity,by rw [div_le_iff₀ (by positivity : 0<2*s)]; linarith⟩
  let F := fun (n : Grid G T) (x : D → U) => exp (θ*deficit η p V A x (slot s P (fun g => (n g).val)))
  let S := rounded G T
  let H := 16*K+B/128 + d*(θ*p/2)
  let C := θ*(512*B+1048578*K+5/2*d*p)
  have key (x : D → U) : exp (H-C)*exp (θ*deficit η p V A x (slot s P (m x))) ≤ ∑ n ∈ S, F n x := by
    have le (g : G) : m x g ≤ T := (single_le_sum (s:=univ) (fun i _ => hm x i) (mem_univ g)).trans (cap x)
    let n := fun g => (⟨⌊m x g⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (le g))⟩ : Fin (⌊T⌋₊+1))
    have hn : n ∈ S := mem_filter.mpr ⟨mem_univ _,(sum_le_sum (s:=univ) (fun i _ => Nat.floor_le (hm x i))).trans (cap x)⟩
    refine le_trans ?_ (single_le_sum (f:=fun n => F n x) (fun n _ => (exp_pos _).le) hn)
    rw [← exp_add]; apply exp_le_exp.mpr
    change _ ≤ θ*deficit η p V A x (slot s P fun g => (⌊m x g⌋₊:ℝ))
    have r := rounded_error hη hs hp hP lip (hm x) x V
    change _ ≤ _+2*(K+d*p) at r
    unfold C H θ; linarith only [r]
  have b := avg_le (joint_mem hw) key
  have eq : avg (joint w) (fun x => ∑ n ∈ S, F n x) = ∑ n ∈ S, avg (joint w) (F n) := by
    simp only [avg,mul_sum]; rw [sum_comm]
  have bound (n : Grid G T) (hn : n ∈ S) : avg (joint w) (F n) ≤ exp (d*(θ*p/2)) :=
    fixed_mgf hη hw pp mgf (slot_cap hs hP (fun g => Nat.cast_nonneg _) (mem_filter.mp hn).2)
  have h := b.trans (eq.trans_le (sum_le_sum bound))
  rw [sum_const,nsmul_eq_mul] at h
  have r := h.trans (mul_le_mul_of_nonneg_right (rounded_size (G:=G) tp) (exp_pos _).le)
  rw [← exp_add] at r
  rw [avg_scale] at r
  apply le_of_mul_le_mul_left _ (exp_pos (H-C))
  change _ ≤ exp (H-C)*exp C
  rw [← exp_add,sub_add_cancel]; exact r

#print axioms light_mgf
#print axioms rounded_size
#print axioms area_step
end
end TransportGame.Pool.Crossing
