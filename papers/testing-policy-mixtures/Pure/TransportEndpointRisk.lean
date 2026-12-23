import Pure.TransportTransferClock

/-! Signed endpoint confidence bound after integrating out the
auxiliary thinning. Both selector and exposure may inspect the raw tape. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] {n : ℕ}
  {s p T z : ℝ} {V : D → ℕ} {P : G → D → ℝ}

theorem exp_event {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : w ∈ stdSimplex ℝ Ω)
    {f : Ω → ℝ} {t B a : ℝ} (tp : 0 ≤ t) (h : avg w (fun x => exp (t*f x)) ≤ exp a)
    (price : a+z ≤ t*B) : avg w (fun x => if B ≤ f x then (1:ℝ) else 0) ≤ exp (-z) := by
  have k (x : Ω) : exp (a+z)*(if B ≤ f x then (1:ℝ) else 0) ≤ exp (t*f x) := by
    split
    · rw [mul_one]; exact exp_le_exp.mpr (price.trans (mul_le_mul_of_nonneg_left (by assumption) tp))
    · rw [mul_zero]; exact (exp_pos _).le
  have e := (avg_le hw k).trans h; rw [avg_scale] at e
  apply le_of_mul_le_mul_left _ (exp_pos (a+z)); rw [← exp_add,add_neg_cancel_right]; exact e

def bigCost (G : Type) [Fintype G] (T z : ℝ) := 4920*√(Fintype.card G+2:ℝ)*√T+20*√T*√z

def smallCost (D G : Type) [Fintype D] [Fintype G] (p T z : ℝ) :=
  512*√(Fintype.card G*T)+1048578*Fintype.card G+5/2*Fintype.card D*p+65536*z

theorem endpoint_risks {η : ℝ} (hη : η ∈ Set.Icc (-(1/2):ℝ) 1) (hs : 1 ≤ s) (he : p=1/(2*s)) (hT : (Fintype.card G:ℝ) ≤ T) (hz : 1 ≤ z)
    (hzT : z ≤ T) (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hv : ∀ i, V i ≤ n) (hn : ⌊s*T⌋₊ ≤ n)
    (budget : ∑ i, p*V i ≤ T) (m : (D → Bin n) → G → ℝ) (hm : ∀ x g, 0 ≤ m x g) (cap : ∀ x, ∑ g, m x g ≤ T) :
    let w := joint (fun i => raw p n (V i))
    let N := fun x => slot s P (m x)
    avg w (fun x => if bigCost G T z ≤ η*charge p V (physicalScore p V) x (N x) then 1 else 0) ≤ exp (-z) ∧
    avg w (fun x => if smallCost D G p T z ≤ deficit η p V (physicalScore p V) x (N x) then 1 else 0) ≤ exp (-z) := by
  intro w N
  have sp : 0 < s := by linarith
  have tp : 0 < T := by linarith
  have zp : 0 < z := by linarith
  have hp : p ∈ Set.Icc (0:ℝ) (1/2) := by rw [he]; exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have p1 : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
  have vw : w ∈ stdSimplex ℝ _ := joint_mem (fun i => raw_mem hp n (V i))
  have hN (x i) : N x i ≤ n := (slot_cap hs hP (hm x) (cap x) i).trans hn
  constructor
  · let t := √z/(16*√T)
    have t0 : 0 ≤ t := by unfold t; positivity
    have t1 : t ≤ 1/16 := by unfold t; rw [div_le_iff₀ (by positivity : 0<16*√T)]; linarith only [sqrt_le_sqrt hzT]
    let C := 4920*√(Fintype.card G+2:ℝ)*√T
    let F := fun (y x : D → Bin n) => t*(η*charge p V (arr p V) y (N x)-C)
    let L := fun (y x : D → Bin n) => t*(η*charge p V (physicalScore p V) y (N x)-C)
    have a := transfer (V:=V) hp F L (exp (64*T*t^2)) (fun x => by
      have r (f : (D → Word n) → ℝ) : avg (aux n D) (fun u => f u-C) = avg (aux n D) f-C := by
        have v : aux n D ∈ stdSimplex ℝ _ := joint_mem fun _ => Reserve.fair_mem
        simp [avg,mul_sub,sum_sub_distrib,← sum_mul,v.2]
      unfold L F; rw [avg_scale,r,avg_scale,thin_charge hp.1 x _ (hN x) hv])
      (fun τ => heavy_mgf (weight_bounds hη).1 p1 (fun i => Slots.tie_valid p1 n (V i)) (fun i => Slots.tie_rate p (hv i)) sp.le budget t0 t1 P
        (fun y => m (τ y)) (fun i y => unbiased p1 (hv i) (hN (τ y) i)))
    have b : 64*T*t^2+z ≤ t*(20*√T*√z) := by
      have q : t*√T = √z/16 := by unfold t; field_simp
      have l := congrArg (fun r : ℝ => r^2) q; rw [mul_pow,div_pow (√z) 16,sq_sqrt tp.le,sq_sqrt zp.le] at l
      nlinarith only [l,congrArg (fun r : ℝ => r*√z) q,sq_sqrt zp.le,zp]
    have d := exp_event (f:=fun x => η*charge p V (physicalScore p V) x (N x)-C) vw t0 a b
    refine le_trans (avg_le vw (fun x => ?_)) d; unfold bigCost; dsimp only [C]; split_ifs <;> first | norm_num1; done | linarith
  · let F := fun (y x : D → Bin n) => 1/65536*deficit η p V (arr p V) y (N x)
    let L := fun (y x : D → Bin n) => 1/65536*deficit η p V (physicalScore p V) y (N x)
    have a := transfer (V:=V) hp F L (exp (1/65536*(512*√(Fintype.card G*T)+1048578*Fintype.card G+5/2*Fintype.card D*p)))
      (fun x => by unfold L F; rw [avg_scale,thin_deficit hp.1 x _ (hN x) hv])
      (fun τ => light_mgf hη (fun i => setup_mem p1 n (V i)) hP hs he hT (fun i x => area_lip p1.1 (V i) x)
        (light_ready p1 V hv hn) (fun y => m (τ y)) (fun y => hm (τ y)) (fun y => cap (τ y)))
    exact exp_event (f:=fun x => deficit η p V (physicalScore p V) x (N x)) vw (by norm_num : (0:ℝ) ≤ 1/65536) a (by unfold smallCost; linarith)

#print axioms endpoint_risks
end
end TransportGame.Pool.Crossing
