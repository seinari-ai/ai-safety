import Pure.TransportCrossing

/-! A crossing inequality for unequal clock lengths. With independent noise
X and X' of the same law and an extra nonnegative count Z, collisions in
width-Z intervals give a linear sign response, also for small E Z. -/
namespace TransportGame.Pool.Crossing
open Finset Real
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {w : I → ℝ} {X : I → ℝ} {v z : ℝ}

def cmp (x y : ℝ) : ℝ := if y < x then 1 else if x < y then -1 else 0

def shift (w X : I → ℝ) (z : ℝ) := avg w fun i => avg w fun j => cmp (X i+z) (X j)

private theorem bucket (hw : w ∈ stdSimplex ℝ I) (hv : 0 ≤ v)
    (hX : avg w (fun i => (X i-v)^2) ≤ v) (hz : 0 ≤ z) :
    z ≤ 4*(2+4*√v+z)*shift w X z := by
  have both (i j : I) : 0 ≤ cmp (X i+z) (X j) + cmp (X j+z) (X i) := by
    unfold cmp; split_ifs <;> linarith
  have flip : avg w (fun i => avg w fun j => cmp (X i+z) (X j) + cmp (X j+z) (X i)) = 2*shift w X z := by
    simp only [avg,shift,mul_add,sum_add_distrib]
    rw [two_mul]; congr 1; simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have pos : 0 ≤ shift w X z := by
    have h := avg_le hw fun i => avg_le hw (both i)
    simp only [avg_const hw,flip] at h; linarith
  rcases hz.eq_or_lt with eq|h
  · exact eq.symm.trans_le (by positivity)
  let b := 1+2*√v
  let a := v-b
  let S := range (⌊2*b/z⌋₊+1)
  let f := fun (j : ℕ) (i : I) => if a ≤ X i ∧ ⌊(X i-a)/z⌋₊ = j then (1:ℝ) else 0
  let g := fun i => ∑ j ∈ S, f j i
  have fg (j : ℕ) (i : I) : 0 ≤ f j i := by unfold f; split <;> norm_num
  have bb : 0 < b := by unfold b; positivity
  have cheb (i : I) : b^2 ≤ b^2*g i + (X i-v)^2 := by
    by_cases H : |X i-v| ≤ b
    · have l : a ≤ X i := by unfold a; linarith [(abs_le.mp H).1]
      have u : X i-a ≤ 2*b := by unfold a; linarith [(abs_le.mp H).2]
      have j : ⌊(X i-a)/z⌋₊ ∈ S := mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by gcongr)))
      have one : 1 ≤ g i := (show 1 ≤ f ⌊(X i-a)/z⌋₊ i by simp [f,l]).trans
        (single_le_sum (f:=fun j => f j i) (fun k _ => fg k i) j)
      linarith only [mul_le_mul_of_nonneg_left one (sq_nonneg b),sq_nonneg (X i-v)]
    · have non : 0 ≤ g i := sum_nonneg fun j _ => fg j i
      have e := pow_le_pow_left₀ bb.le (le_of_not_ge H) 2
      rw [sq_abs] at e; linarith only [e,mul_nonneg (sq_nonneg b) non]
  have half : 1/2 ≤ ∑ j ∈ S, avg w (f j) := by
    have e := avg_le hw cheb
    have plus (u r : I → ℝ) : avg w (fun i => u i+r i) = avg w u+avg w r := by simp [avg,mul_add,sum_add_distrib]
    rw [avg_const hw,plus,avg_scale] at e
    have eq : avg w g = ∑ j ∈ S, avg w (f j) := by simp only [avg,g,mul_sum]; rw [sum_comm]
    rw [← eq]; apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    have big : 4*v ≤ b^2 := by unfold b; nlinarith [sq_sqrt hv,sqrt_nonneg v]
    linarith only [big,hv,hX,e]
  have sub (i j : I) : 2*(∑ k ∈ S, f k i * f k j) ≤ cmp (X i+z) (X j) + cmp (X j+z) (X i) := by
    have cut (x : ℝ) (l : a ≤ x) : a+⌊(x-a)/z⌋₊*z ≤ x ∧ x < a+(⌊(x-a)/z⌋₊+1:ℝ)*z := by
      have e := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr l) h.le))
      have r := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one ((x-a)/z))
      constructor <;> linarith
    by_cases m : a ≤ X i ∧ a ≤ X j ∧ ⌊(X i-a)/z⌋₊ = ⌊(X j-a)/z⌋₊
    · obtain ⟨hi,hj,e⟩ := m
      have ci := cut (X i) hi; have cj := cut (X j) hj; rw [e] at ci
      have eq : cmp (X i+z) (X j) + cmp (X j+z) (X i) = 2 := by
        simp [cmp,show X j < X i+z by linarith [ci.1,cj.2],show X i < X j+z by linarith [ci.2,cj.1]]; norm_num
      rw [eq]; simp [f,hi,hj,e]; split <;> norm_num
    · have no (k : ℕ) : f k i * f k j = 0 := by unfold f; split_ifs <;> first | ring1 | grind
      simpa [no] using both i j
  have bound : ∑ k ∈ S, (avg w (f k))^2 ≤ shift w X z := by
    have e := avg_le hw fun i => avg_le hw (sub i)
    rw [flip] at e
    have eq : avg w (fun i => avg w fun j => 2*∑ k ∈ S, f k i*f k j) = 2*∑ k ∈ S, (avg w (f k))^2 := by
      simp_rw [avg_scale]; congr 1
      simp only [avg,mul_sum,sq,sum_mul]
      rw [sum_comm (s:=S)]; exact sum_congr rfl fun i _ => by
        rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    linarith only [eq,e]
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => avg w (f k))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
  have sc : (S.card:ℝ)*z ≤ 2+4*√v+z := by
    simp only [S,card_range,Nat.cast_add,Nat.cast_one]
    have e := (le_div_iff₀ h).mp (Nat.floor_le (show 0 ≤ 2*b/z by positivity)); unfold b at e; linarith
  have e := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) half 2).trans (cs.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_right e hz,mul_le_mul_of_nonneg_right sc pos]

theorem shift_mean {r : J → ℝ} {Z : J → ℝ} {μ : ℝ}
    (hw : w ∈ stdSimplex ℝ I) (hv : 0 ≤ v) (hX : avg w (fun i => (X i-v)^2) ≤ v)
    (hr : r ∈ stdSimplex ℝ J) (hz : ∀ j, 0 ≤ Z j) (hm : avg r Z = μ)
    (var : avg r (fun j => (Z j-μ)^2) ≤ μ) :
    μ ≤ 4*(3+4*√v+μ)*avg r (fun j => shift w X (Z j)) := by
  let A := 2+4*√v
  let L := A+1+μ
  have a : 0 < A := by unfold A; positivity
  have m : 0 ≤ μ := hm ▸ (show 0 ≤ avg r Z from sum_nonneg fun j _ => mul_nonneg (hr.1 j) (hz j))
  have l : 0 < L := by unfold L; positivity
  have step (j : J) : 2*L*Z j - A*Z j - (Z j-μ)^2 - 2*μ*Z j + μ^2 ≤ 4*L^2*shift w X (Z j) := by
    apply le_of_mul_le_mul_left _ (show 0 < A + Z j from add_pos_of_pos_of_nonneg a (hz j))
    have e : Z j ≤ 4*(A+Z j)*shift w X (Z j) := bucket hw hv hX (hz j)
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg L),mul_nonneg (hz j) (sq_nonneg (L-(A+Z j)))]
  have e := avg_le hr step
  have sub (u v : J → ℝ) : avg r (fun i => u i-v i) = avg r u-avg r v := by simp [avg,mul_sub,sum_sub_distrib]
  have plus (u v : J → ℝ) : avg r (fun i => u i+v i) = avg r u+avg r v := by simp [avg,mul_add,sum_add_distrib]
  simp only [plus,sub,avg_const hr,avg_scale,hm] at e
  apply le_of_mul_le_mul_left _ l
  have eq : L = 3+4*√v+μ := by unfold L A; ring
  rw [← eq]; linarith only [e,var,show L*μ = (A+1+μ)*μ from rfl]

variable {n k : ℕ} {p : ℝ}

def count (u : Word n) := hits u true

def trial (n k : ℕ) (p : ℝ) := avg (iid (bit p) n) fun u => avg (iid (bit p) k) fun v => cmp (count u) (count v)

private theorem statistics (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    avg (iid (bit p) n) count = (n:ℝ)*p ∧
    avg (iid (bit p) n) (fun i => (count i - (n:ℝ)*p)^2) ≤ (n:ℝ)*p := by
  let P := fun _ : Fin n => bit p
  have h (i : Fin n) : P i ∈ stdSimplex ℝ Bool := valid hp
  constructor
  · unfold count hits iid; rw [avg_sum]
    have e (i : Fin n) : avg (joint P) (fun u => hit true (u i)) = p := by
      rw [marginal h i (hit true)]; simp [avg,hit,P,bit]
    change ∑ i, avg (joint P) (fun u => hit true (u i)) = _
    simp [e]
  · simpa [P,bit,count,iid] using SplitScore.count_variance h true

theorem trial_add (hp : p ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    (k:ℝ)*p ≤ 4*(3+4*√((n:ℝ)*p)+(k:ℝ)*p)*trial (n+k) n p := by
  let e : Word n × Word k ≃ Word (n+k) := {
    toFun := fun a => Fin.append a.1 a.2
    invFun := fun f => (fun i => f (Fin.castAdd k i), fun j => f (Fin.natAdd n j))
    left_inv := fun a => by ext i <;> simp
    right_inv := fun f => by funext i; exact Fin.addCases (fun u => by simp) (fun v => by simp) i }
  have mem (n : ℕ) : iid (bit p) n ∈ stdSimplex ℝ (Word n) := joint_mem fun _ => valid hp
  have h := shift_mean (mem n) (mul_nonneg (Nat.cast_nonneg _) hp.1) (statistics hp n).2 (mem k)
    (fun u => hits_pos u true) (statistics hp k).1 (statistics hp k).2
  refine h.trans_eq ?_; congr 1
  unfold shift trial avg; simp only [mul_sum]
  rw [sum_comm,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have f : count (e a) = count a.1+count a.2 := by
    unfold count hits; rw [Fin.sum_univ_add]; simp [e]
  have b : iid (bit p) (n+k) (e a) = iid (bit p) n a.1 * iid (bit p) k a.2 := by
    unfold iid joint; rw [Fin.prod_univ_add]; simp [e]
  rw [f,b]; exact sum_congr rfl fun u _ => by unfold count; ring

theorem trial_swap (n k : ℕ) (p : ℝ) : trial n k p = -trial k n p := by
  unfold trial avg; simp only [mul_sum,← sum_neg_distrib]
  rw [sum_comm]; refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have eq : cmp (count v) (count u) = -cmp (count u) (count v) := by
    unfold cmp; split_ifs <;> first | norm_num1; done | linarith
  rw [eq]; ring

def clockArea (N V : ℕ) (p : ℝ) := p*((∑ j ∈ range N, trial j V p) - ∑ j ∈ range V, trial j V p)

theorem telescoping (a b : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (a+b), f j) - ∑ j ∈ range a, f j = ∑ j ∈ range b, f (a+j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc,sum_range_succ,sum_range_succ _ b]; linarith

theorem triangle (k : ℕ) : 2*(∑ j ∈ range k, (j:ℝ)) = k*((k:ℝ)-1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,Nat.cast_add,Nat.cast_one]; linarith

private theorem oriented (hp : p ∈ Set.Icc (0:ℝ) 1) (N V : ℕ) :
    let d := |(N:ℝ)-V| * p
    d^2 - d*p ≤ 8*(3+4*√((V:ℝ)*p)+d)*clockArea N V p := by
  have pp := hp.1
  rcases le_total V N with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    let L := 4*(3+4*√((V:ℝ)*p)+(k:ℝ)*p)
    have e (j : ℕ) (hj : j ∈ range k) : (j:ℝ)*p ≤ L*trial (V+j) V p := by
      have a := trial_add hp V j
      have pos := nonneg_of_mul_nonneg_right ((show 0 ≤ (j:ℝ)*p by positivity).trans a) (by positivity)
      have jk : (j:ℝ) ≤ k := by exact_mod_cast (mem_range.mp hj).le
      exact a.trans (mul_le_mul_of_nonneg_right (by unfold L; gcongr) pos)
    have u := sum_le_sum e
    rw [← sum_mul,← mul_sum] at u
    rw [clockArea,telescoping]; unfold L at u
    linarith only [mul_le_mul_of_nonneg_left u pp,congrArg (fun a : ℝ => a*p^2) (triangle k)]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.cast_add,sub_add_cancel_left,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    let L := 4*(3+4*√(((N:ℝ)+k)*p)+(k:ℝ)*p)
    have e (j : ℕ) (hj : j ∈ range k) : ((k:ℝ)-j)*p ≤ L*(-trial (N+j) (N+k) p) := by
      have a := trial_add hp (N+j) (k-j)
      have jk := (mem_range.mp hj).le
      rw [show N+j+(k-j)=N+k by omega,Nat.cast_sub jk,Nat.cast_add,trial_swap (N+k) (N+j)] at a
      have jr : (j:ℝ) ≤ k := by exact_mod_cast jk
      have pos := nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr jr) pp).trans a) (by have := sub_nonneg.mpr jr; positivity)
      exact a.trans (mul_le_mul_of_nonneg_right (by unfold L; gcongr; linarith) pos)
    have u := sum_le_sum e
    rw [← sum_mul,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_neg_distrib] at u
    rw [clockArea,← neg_sub (∑ j ∈ range (N+k), trial j (N+k) p),telescoping]; unfold L at u
    linarith only [mul_le_mul_of_nonneg_left u pp,congrArg (fun a : ℝ => a*p^2) (triangle k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg p)]

theorem clock_bin (hp : p ∈ Set.Icc (0:ℝ) 1) (N V : ℕ) :
    let x := 2*p*|(N:ℝ)-V|
    x^2 ≤ 32*(1+√(2*p*V)+x)*(4*(clockArea N V p+p)) := by
  have pp := hp.1
  have e := oriented hp N V
  let d := |(N:ℝ)-V| * p
  have dp : 0 ≤ d := by unfold d; positivity
  have f : d^2 ≤ 8*(3+4*√((V:ℝ)*p)+d)*(clockArea N V p+p) := by
    change d^2 - d*p ≤ 8*(3+4*√((V:ℝ)*p)+d)*clockArea N V p at e
    linarith only [e,pp,mul_nonneg dp pp,mul_nonneg (sqrt_nonneg ((V:ℝ)*p)) pp]
  have g := nonneg_of_mul_nonneg_right ((sq_nonneg d).trans f) (by positivity)
  have r := Real.sqrt_le_sqrt (show (V:ℝ)*p ≤ 2*p*V by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) V) pp])
  have s := f.trans (mul_le_mul_of_nonneg_right (show 8*(3+4*√((V:ℝ)*p)+d) ≤ 32*(1+√(2*p*V)+2*d) by linarith) g)
  dsimp only; rw [show 2*p*|(N:ℝ)-V| = 2*d by unfold d; ring]; linarith only [s]

variable {D : Type} [Fintype D] {T ε : ℝ}

theorem clock_total (hp : p ∈ Set.Icc (0:ℝ) 1) (N V : D → ℕ) (hT : 0 < T) (he : 0 < ε)
    (budget : ∑ a, 2*p*V a ≤ T*2)
    (gap : 2*T*ε - 2*Fintype.card D*p ≤ ∑ a, 2*p*|(N a:ℝ)-V a|)
    (mesh : 2*Fintype.card D*p ≤ T*ε) :
    Pool.signal (Fintype.card D) ε T ≤ 2048*((∑ a, clockArea (N a) (V a) p)+Fintype.card D*p) := by
  have pp := hp.1
  have z := SplitScore.aggregate (x:=fun a => 2*p*|(N a:ℝ)-V a|) hT he (fun _ => by positivity)
    (by linarith only [gap,mesh]) (fun _ => by positivity) budget
    (e:=fun a => 4*(clockArea (N a) (V a) p+p)) (fun a => nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (clock_bin hp (N a) (V a))) (by positivity)) (fun a => clock_bin hp (N a) (V a))
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at z; linarith only [z]

theorem floor_total {s : ℝ} (hs : 1 ≤ s) (hT : 0 < T) (he : 0 < ε)
    (b v : D → ℝ) (hb : ∀ a, 0 ≤ b a) (hv : ∀ a, 0 ≤ v a) (sum : ∑ a, v a ≤ T)
    (gap : 2*T*ε ≤ ∑ a, |b a-v a|) (mesh : (Fintype.card D:ℝ)/s ≤ T*ε) :
    Pool.signal (Fintype.card D) ε T ≤ 2048*((∑ a,
      clockArea ⌊s*b a⌋₊ ⌊s*v a⌋₊ (1/(2*s))) + Fintype.card D*(1/(2*s))) := by
  have sp : 0 < s := by linarith
  have p : 1/(2*s) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by rw [div_le_iff₀ (by positivity : 0<2*s)]; linarith⟩
  have scale : 2*(1/(2*s)) = 1/s := by field_simp
  have ds : 2*(Fintype.card D:ℝ)*(1/(2*s)) = Fintype.card D/s := by field_simp
  refine clock_total p (fun a => ⌊s*b a⌋₊) (fun a => ⌊s*v a⌋₊) hT he ?_ ?_ (ds.trans_le mesh)
  · refine (sum_le_sum (g:=v) (fun a _ => ?_)).trans (sum.trans (by linarith))
    rw [scale,one_div,inv_mul_le_iff₀ sp]; exact Nat.floor_le (mul_nonneg sp.le (hv a))
  · have f (a : D) : |b a-v a| - 1/s ≤ 2*(1/(2*s))*|(⌊s*b a⌋₊:ℝ)-⌊s*v a⌋₊| := by
      rw [scale,one_div,← div_eq_inv_mul,sub_le_iff_le_add,← one_div,← add_div,le_div_iff₀ sp,
        show |b a-v a| * s = |s*(b a-v a)| by rw [abs_mul,abs_of_pos sp,mul_comm]]
      have x := abs_le.mp (le_refl |(⌊s*b a⌋₊:ℝ)-⌊s*v a⌋₊|)
      have a₁ := Nat.floor_le (mul_nonneg sp.le (hb a))
      have a₂ := Nat.floor_le (mul_nonneg sp.le (hv a))
      rw [abs_le]; constructor <;> linarith [x.1,x.2,Nat.lt_floor_add_one (s*b a),Nat.lt_floor_add_one (s*v a)]
    rw [ds]; apply le_trans _ (sum_le_sum (s:=univ) (fun a _ => f a))
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]; exact sub_le_sub_right gap _

#print axioms trial_add
#print axioms clock_total
#print axioms floor_total
end
end TransportGame.Pool.Crossing
