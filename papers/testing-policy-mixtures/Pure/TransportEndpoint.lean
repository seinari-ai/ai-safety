import Pure.TransportEndpointRisk

/-! Signed deviations and the observable far alternative at
confidence 1−2 exp(−z), for arbitrary raw-tape adaptive exposures. -/
namespace TransportGame.Pool.Crossing
open Finset Real Categorical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] {n : ℕ}
  {s p T z ε : ℝ} {V : D → ℕ} {P : G → D → ℝ} {y : D → ℝ}

def reference (s T : ℝ) (y : D → ℝ) (i : D) := ⌊s*(T*y i)⌋₊

omit [DecidableEq D] [Nonempty G] in
theorem far_signal (hs : 1 ≤ s) (ht : 0 < T) (he : 0 < ε) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (hy : y ∈ stdSimplex ℝ D) (far : ∀ q ∈ stdSimplex ℝ G, ε ≤ tv (fun i => ∑ g, q g*P g i) y)
    (m : G → ℝ) (hm : ∀ g, 0 ≤ m g) (sum : ∑ g, m g = T) (mesh : (Fintype.card D:ℝ)/s ≤ T*ε) :
    Pool.signal (Fintype.card D) ε T ≤ 2048*((∑ i, clockArea (slot s P m i) (reference s T y i) (1/(2*s)))+Fintype.card D*(1/(2*s))) := by
  let q := fun g => m g/T
  have v : q ∈ stdSimplex ℝ G := ⟨fun g => div_nonneg (hm g) ht.le,by unfold q; rw [← sum_div,sum,div_self ht.ne']⟩
  refine floor_total hs ht he (fun i => ∑ g, P g i*m g) (fun i => T*y i)
    (fun i => sum_nonneg fun g _ => mul_nonneg ((hP g).1 i) (hm g)) (fun i => mul_nonneg ht.le (hy.1 i))
    (by rw [← mul_sum,hy.2,mul_one]) ?_ mesh
  have e (i : D) : |(∑ g, P g i*m g)-T*y i| = T*|(∑ g, q g*P g i)-y i| := by
    have a : ∑ g, P g i*m g = T*∑ g, q g*P g i := by rw [mul_sum]; exact sum_congr rfl fun g _ => by unfold q; field_simp
    rw [a,← mul_sub,abs_mul,abs_of_pos ht]
  simp_rw [e]; rw [← mul_sum]; have a := far q v; unfold tv at a; linarith only [mul_le_mul_of_nonneg_left a ht.le]

omit [DecidableEq D] in
theorem split_deficit {η : ℝ} (hη : η ∈ Set.Icc (-(1/2):ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (x : D → Bin n) (N V : D → ℕ) :
    (η-η^2/2)*(∑ i, clockArea (N i) (V i) p) - η*∑ i, score p (V i) (x i) (N i) ≤
      η*charge p V (physicalScore p V) x N + deficit η p V (physicalScore p V) x N + Fintype.card D*p/2 := by
  have pp := hp.1
  have e (i : D) : (η-η^2/2)*clockArea (N i) (V i) p - η*score p (V i) (x i) (N i) ≤
      η*(if p*V i ≤ 1 then 0 else clockArea (N i) (V i) p - physicalScore p V i (x i) (N i)) +
      (if p*V i ≤ 1 then (η-η^2/2)*clockArea (N i) (V i) p - η*physicalScore p V i (x i) (N i) else 0) + p/2 := by
    have a := clock_bin hp (N i) (V i)
    have q := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a) (by positivity)
    have le : η^2 ≤ 1 := by nlinarith [(weight_bounds hη).1,sq_abs η,abs_nonneg η]
    unfold physicalScore; split <;> linarith only [mul_nonneg (sq_nonneg η) q,mul_le_of_le_one_left pp le,pp]
  have a := sum_le_sum (s:=univ) fun i _ => e i
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc] at a
  exact a

def endpointNoise (K T z : ℝ) := 4920*√(K+2)*√T+20*√T*√z+512*√(K*T)+1048578*K+65536*z+4

theorem noise_cost (D G : Type) [Fintype D] [Fintype G] (T z : ℝ) (mesh : Fintype.card D*p ≤ 1) :
    bigCost G T z + smallCost D G p T z + Fintype.card D*p ≤ endpointNoise (Fintype.card G) T z := by
  unfold bigCost smallCost endpointNoise; linarith only [mesh]

private theorem endpoint_if {η : ℝ} (hs : 1 ≤ s) (hT : (Fintype.card G:ℝ) ≤ T) (hz : 1 ≤ z) (hzT : z ≤ T)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hv : ∀ i, V i ≤ n) (hn : ⌊s*T⌋₊ ≤ n)
    (budget : ∑ i, (1/(2*s))*V i ≤ T) (mesh : Fintype.card D*(1/(2*s)) ≤ 1)
    (hη : η ∈ Set.Icc (-(1/2):ℝ) 1)
    (m : (D → Bin n) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g ≤ T)
    (E : (D → Bin n) → Prop) [DecidablePred E]
    (bad : ∀ x, E x → let p := 1/(2*s); let N := slot s P (m x)
      endpointNoise (Fintype.card G) T z ≤ (η-η^2/2)*(∑ i, clockArea (N i) (V i) p) -
        η*(∑ i, score p (V i) (x i) (N i)) + Fintype.card D*p/2) :
    avg (joint (fun i => raw (1/(2*s)) n (V i))) (fun x => if E x then 1 else 0) ≤ 2*exp (-z) := by
  let p := 1/(2*s)
  let N := fun x => slot s P (m x)
  have sp : 0 < s := by linarith
  have hp : p ∈ Set.Icc (0:ℝ) (1/2) := ⟨by unfold p; positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have w := joint_mem (fun i => raw_mem hp n (V i))
  have price := noise_cost D G T z mesh
  obtain ⟨a,b⟩ := endpoint_risks hη hs (show p=1/(2*s) from rfl) hT hz hzT hP hv hn budget m hm cap
  have plus {Ω : Type} [Fintype Ω] (w f g : Ω → ℝ) : avg w f + avg w g = avg w (fun x => f x+g x) := by simp [avg,mul_add,sum_add_distrib]
  have r := add_le_add a b; rw [plus,← two_mul] at r
  refine le_trans (avg_le w fun x => ?_) r
  have l := split_deficit hη (p:=p) ⟨hp.1,by linarith [hp.2]⟩ x (N x) V
  change bigCost G T z + smallCost D G p T z + Fintype.card D*p ≤ _ at price
  split_ifs with ex <;> first | norm_num1; done | skip
  have d := bad x ex
  dsimp only at d
  dsimp only [p,N] at *
  linarith

/-- A single quadratic penalty pays for either deviation direction. -/
theorem endpoint_signed {η : ℝ} (hs : 1 ≤ s) (hT : (Fintype.card G:ℝ) ≤ T) (hz : 1 ≤ z) (hzT : z ≤ T)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hv : ∀ i, V i ≤ n) (hn : ⌊s*T⌋₊ ≤ n)
    (budget : ∑ i, (1/(2*s))*V i ≤ T) (mesh : Fintype.card D*(1/(2*s)) ≤ 1)
    (hη : η ∈ Set.Icc (-(1/2):ℝ) 1)
    (m : (D → Bin n) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g ≤ T) :
    let p := 1/(2*s)
    let N := fun x => slot s P (m x)
    avg (joint (fun i => raw p n (V i))) (fun x => if endpointNoise (Fintype.card G) T z
      ≤ (η-η^2/2)*(∑ i, clockArea (N x i) (V i) p) - η*∑ i, score p (V i) (x i) (N x i)
      then 1 else 0) ≤ 2*exp (-z) := by
  intro p N
  refine endpoint_if hs hT hz hzT hP hv hn budget mesh hη m hm cap _ ?_
  intro x h
  have sp : 0 < s := by linarith
  exact le_add_of_le_of_nonneg h (by positivity)

theorem endpoint_upper {α : ℝ} (hs : 1 ≤ s) (hT : (Fintype.card G:ℝ) ≤ T) (hz : 1 ≤ z) (hzT : z ≤ T)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hv : ∀ i, V i ≤ n) (hn : ⌊s*T⌋₊ ≤ n)
    (budget : ∑ i, (1/(2*s))*V i ≤ T) (mesh : Fintype.card D*(1/(2*s)) ≤ 1)
    (ha : 0 < α) (ha' : α ≤ 1/4)
    (m : (D → Bin n) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g ≤ T) :
    let p := 1/(2*s)
    let N := fun x => slot s P (m x)
    avg (joint (fun i => raw p n (V i))) (fun x => if endpointNoise (Fintype.card G) T z/(2*α)
      ≤ (∑ i, score p (V i) (x i) (N x i)) - (1+α)*(∑ i, clockArea (N x i) (V i) p)
      then 1 else 0) ≤ 2*exp (-z) := by
  intro p N
  refine endpoint_if hs hT hz hzT hP hv hn budget mesh
    (show -(2*α) ∈ Set.Icc (-(1/2):ℝ) 1 by constructor <;> linarith) m hm cap _ ?_
  intro x h
  have sp : 0 < s := by linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  dsimp only [N,p] at *
  linarith only [(div_le_iff₀ (by positivity : 0 < 2*α)).mp h]

theorem endpoint_lower {α : ℝ} (hs : 1 ≤ s) (hT : (Fintype.card G:ℝ) ≤ T) (hz : 1 ≤ z) (hzT : z ≤ T)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hv : ∀ i, V i ≤ n) (hn : ⌊s*T⌋₊ ≤ n)
    (budget : ∑ i, (1/(2*s))*V i ≤ T) (mesh : Fintype.card D*(1/(2*s)) ≤ 1)
    (ha : 0 < α) (ha' : α ≤ 1/4)
    (m : (D → Bin n) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g ≤ T) :
    let p := 1/(2*s)
    let N := fun x => slot s P (m x)
    avg (joint (fun i => raw p n (V i))) (fun x => if endpointNoise (Fintype.card G) T z/(2*α)
      ≤ (1-α)*(∑ i, clockArea (N x i) (V i) p) - (∑ i, score p (V i) (x i) (N x i))
      then 1 else 0) ≤ 2*exp (-z) := by
  intro p N
  refine endpoint_if hs hT hz hzT hP hv hn budget mesh
    (show 2*α ∈ Set.Icc (-(1/2):ℝ) 1 by constructor <;> linarith) m hm cap _ ?_
  intro x h
  have sp : 0 < s := by linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  dsimp only [N,p] at *
  linarith only [(div_le_iff₀ (by positivity : 0 < 2*α)).mp h]

theorem endpoint (hs : 1 ≤ s) (hT : (Fintype.card G:ℝ) ≤ T) (hz : 1 ≤ z) (hzT : z ≤ T)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (he : 0 < ε)
    (far : ∀ q ∈ stdSimplex ℝ G, ε ≤ tv (fun i => ∑ g, q g*P g i) y)
    (hn : ⌊s*T⌋₊ ≤ n) (hd : (Fintype.card D:ℝ) ≤ s) (mesh : (Fintype.card D:ℝ)/s ≤ T*ε)
    (m : (D → Bin n) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g = T) :
    let p := 1/(2*s)
    let V := reference s T y
    avg (joint (fun i => raw p n (V i))) (fun x => if (∑ i, score p (V i) (x i) (slot s P (m x) i)) ≤
      Pool.signal (Fintype.card D) ε T / 4096 - endpointNoise (Fintype.card G) T z then 1 else 0) ≤ 2*exp (-z) := by
  intro p V
  have sp : 0 < s := by linarith
  have tp : 0 < T := by linarith
  have hv (i) : V i ≤ n := (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right tp.le ((single_le_sum (s:=univ) (fun j _ => hy.1 j) (mem_univ i)).trans_eq hy.2)) sp.le)).trans hn
  have budget : ∑ i, p*V i ≤ T := by
    refine le_trans (b:=∑ i, T*y i) (sum_le_sum fun i _ => ?_) (by rw [← mul_sum,hy.2,mul_one])
    have a := Nat.floor_le (mul_nonneg sp.le (mul_nonneg tp.le (hy.1 i)))
    unfold p V reference; rw [one_div,inv_mul_le_iff₀ (by positivity : 0<2*s)]; nlinarith [mul_nonneg sp.le (mul_nonneg tp.le (hy.1 i))]
  have m1 : Fintype.card D*p ≤ 1 := by unfold p; rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<2*s)]; linarith
  refine endpoint_if hs hT hz hzT hP hv hn budget m1 (show (1:ℝ) ∈ Set.Icc (-(1/2):ℝ) 1 by constructor <;> norm_num)
    m hm (fun x => (cap x).le) _ ?_
  intro x h
  have gap := far_signal hs tp he hP hy far (m x) (hm x) (cap x) mesh
  change _ ≤ 2048*((∑ i, clockArea (slot s P (m x) i) (V i) p)+Fintype.card D*p) at gap
  dsimp only [p,V] at *
  linarith only [gap,h]

#print axioms endpoint_signed
#print axioms endpoint_upper
#print axioms endpoint_lower
#print axioms endpoint
end
end TransportGame.Pool.Crossing
