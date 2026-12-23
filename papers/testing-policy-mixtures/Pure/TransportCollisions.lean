import Pure.TransportClockDrift

/-! One physical tick risks two simultaneous reserve removals or a
removal with an insertion. Pay unordered pairs and mixed pairs once.
The hazard is exponentiated over the original independent slots. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical Threshold
open scoped Classical
noncomputable section
variable {D G I : Type} [Fintype D] [Fintype G] [Fintype I] [DecidableEq I]
  {M H T r : ℕ} {P : G → D → ℝ} {y : D → ℝ}

def load (u : I → Bool) := ∑ i, hit true (u i)

def collision (M : ℕ) (u : I → Bool) := load u / M + load u * (load u - 1) / 2

omit [DecidableEq I] in
theorem load_card (u : I → Bool) : load u = (#{i | u i = true}:ℝ) := by
  rw [← mul_one ((#{i | u i = true}):ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl; intro i _; cases u i <;> simp [hit]

omit [DecidableEq I] in
private theorem pairs_pos (u : I → Bool) : 0 ≤ load u * (load u-1) := by
  rw [load_card]; generalize #{i | u i = true} = n; cases n <;> simp; positivity

omit [DecidableEq I] in
theorem collision_pos (M : ℕ) (u : I → Bool) : 0 ≤ collision M u := by
  apply add_nonneg (div_nonneg (by rw [load_card]; positivity) (by positivity)) (div_nonneg (pairs_pos u) (by norm_num))

omit [Fintype G] in
private theorem tick_bound (u : Address D M H → Bool) (o : Option (G × D)) (bad : ¬cleanTick u o) :
    1 ≤ (if o.isSome then load u else 0) + load u*(load u-1)/2 := by
  have ex : ∃ i, u i = true := by
    by_contra! h; exact bad (Or.inl (fun i => by simpa using h i))
  obtain ⟨i,hi⟩ := ex
  let s := univ.filter (fun j => u j = true)
  have im : i ∈ s := mem_filter.mpr ⟨mem_univ _,hi⟩
  cases o with
  | some o =>
    have l : 1 ≤ load u := by rw [load_card]; exact_mod_cast card_pos.mpr ⟨i,im⟩
    simp only [Option.isSome_some,if_true]; linarith only [l,pairs_pos u]
  | none =>
    have b : ∃ j ∈ s, j ≠ i := by
      by_contra! h; apply bad; right; refine ⟨rfl,i,fun j => ?_⟩
      by_cases e : j = i
      · simp [e,hi]
      · have a : u j ≠ true := fun q => e (h j (mem_filter.mpr ⟨mem_univ _,q⟩)); simp [e,a]
    obtain ⟨j,jm,ne⟩ := b
    have l : 2 ≤ load u := by rw [load_card]; exact_mod_cast one_lt_card.mpr ⟨j,jm,i,im,ne⟩
    simp only [Option.isSome_none,Bool.false_eq_true,if_false]; nlinarith

private theorem pair_rate (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (H : ℕ) (hr : 0 < r) (le : r ≤ H) (M : ℕ)
    (mass : ∑ i, p i/(H:ℝ) = 1/(M:ℝ)) :
    avg (joint (fun i => marked H (p i))) (fun x => collision M (fun i => expires (x i) r)) ≤ 3/(2*(M:ℝ)^2) := by
  let P := fun i => marked H (p i)
  have hv : ∀ i, P i ∈ stdSimplex ℝ _ := fun i => pair_mem (valid (hp i)) (uniform_mem (hr.trans_le le))
  let a := fun z : Bool × Fin H => hit true (expires z r)
  let A := fun x : I → Bool × Fin H => ∑ i, a (x i)
  have mu (i : I) : avg (P i) a = p i/H := by
    have e := conditional_tick (p i) hr le (fun _ => 1) (by intros; rfl)
    simp only [one_mul,alive_mean,min_eq_right le] at e
    exact e.trans (by field_simp)
  have mean : avg (joint P) A = 1/(M:ℝ) := by
    unfold A; rw [avg_sum]; refine Eq.trans ?_ mass; exact sum_congr rfl fun i _ => (marginal hv i a).trans (mu i)
  have fact (x : I → Bool × Fin H) : A x * (A x - 1) = ∑ i, ∑ j, if j = i then 0 else a (x i)*a (x j) := by
    unfold A; rw [sum_mul]; apply sum_congr rfl; intro i _
    rw [mul_sub,mul_one,mul_sum,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => if j=i then 0 else a (x i)*a (x j)) (mem_univ i)]
    have sq : a (x i)*a (x i) = a (x i) := by unfold a hit; split <;> norm_num
    rw [if_pos rfl,sq,add_sub_cancel_left,zero_add]; exact sum_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm
  have cross : avg (joint P) (fun x => A x * (A x - 1)) ≤ (1/(M:ℝ))^2 := by
    simp_rw [fact,avg_sum]; rw [← mass,sq,sum_mul]; simp_rw [mul_sum]
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; by_cases e : j = i
    · simp only [e,if_true,avg_const (joint_mem hv)]; exact mul_self_nonneg _
    · simp only [if_neg e]; rw [distinct hv i j e a a,mu,mu]
  have eq : avg (joint P) (fun x => collision M (fun i => expires (x i) r)) =
      avg (joint P) A/M + avg (joint P) (fun x => A x * (A x-1))/2 := by
    simp only [avg,collision,load,A,a,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div]
  rw [eq,mean]; apply (add_le_add le_rfl (div_le_div_of_nonneg_right cross (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  ring

variable [DecidableEq D]

theorem collision_rate (hm : 1 ≤ (M:ℝ)) (hy : y ∈ stdSimplex ℝ D) (hr : 0 < r) (le : r ≤ H) :
    avg (joint (markedLaw M H y)) (fun x => collision M (removals x r)) ≤ 3/(2*(M:ℝ)^2) := by
  have hh := hr.trans_le le
  apply pair_rate (fun i : Address D M H => rates M H y i.2.1 i.2.2) (fun i => valid_rates hm hy H _ _) H hr le M
  simp only [rates,Fintype.sum_prod_type,card_univ,Fintype.card_bool,Nat.cast_ofNat,sum_const,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_div,hy.2,Nat.cast_mul]
  field_simp

omit [DecidableEq D] in
private theorem trace_price (hm : 1 ≤ (M:ℝ)) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    {p : Clock.History G D → G → ℝ} (hp : ∀ h, p h ∈ stdSimplex ℝ G)
    (x : Full D M H) (f : Clock.History G D → ℝ) (hf : ∀ h, f h ∈ Set.Icc (0:ℝ) 1)
    (safe : ∀ h, h.length = H → cleanPath x h → f h = 0)
    (k : ℕ) (h : Clock.History G D) (len : h.length+k = H) (good : cleanPath x h) :
    Clock.physical M P p f k h ≤ ∑ j ∈ range k, collision M (removals x (j+1)) := by
  induction k generalizing h with
  | zero => simp [Clock.physical,safe h len good]
  | succ k ih =>
    let u := removals x (k+1)
    let c := ∑ j ∈ range k, collision M (removals x (j+1))
    let F := fun b : Bool => c + ((if b then load u else 0) + load u*(load u-1)/2)
    have bound (o : Option (G × D)) : Clock.physical M P p f k (o::h) ≤ F o.isSome := by
      by_cases e : cleanTick u o
      · have next : cleanPath x (o::h) := by rw [cleanPath,show H-h.length=k+1 by omega]; exact ⟨good,e⟩
        apply (ih _ (by simp; omega) next).trans
        apply le_add_of_nonneg_right; apply add_nonneg
        · split; rw [load_card]; positivity; exact le_rfl
        · exact div_nonneg (pairs_pos _) (by norm_num)
      · have cp : 0 ≤ c := sum_nonneg fun _ _ => collision_pos ..
        exact (Clock.physical_range M hp hP hm f hf _ _).2.trans ((tick_bound u o e).trans (le_add_of_nonneg_left cp))
    rw [Clock.physical,sum_range_succ]
    refine le_trans (b:=Clock.step M P p h (fun o => F o.isSome)) ?_ ?_
    · unfold Clock.step
      have mm : 0 ≤ 1 - 1/(M:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
      apply add_le_add (mul_le_mul_of_nonneg_left (bound none) mm)
      apply sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_left (avg_le (Clock.label_mem hp hP h a) fun g => bound (some (g,a)))
        (div_nonneg ((Clock.mix_mem hp hP h).1 _) (by positivity))
    · rw [step_bit hp hP M h F]; change _ ≤ c+collision M u
      apply le_of_eq; simp [F,avg,bit,collision]; ring

omit [DecidableEq D] [Fintype G] in
private theorem budget_hazard {x : Full D M H} (ok : admissible x) {h : Clock.History G D} (len : h.length = H) :
    total (pathBudget x) h = hazard (fun _ => alive) H x + (H:ℝ)/M := by
  unfold pathBudget; rw [total_before,len,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  congr 1; unfold hazard; apply sum_congr rfl; intro j hj
  have q : H - (h.drop (j+1)).length = j+1 := by rw [List.length_drop,len]; have := mem_range.mp hj; omega
  rw [q,mass]; simp only [← sum_div,Nat.cast_succ,mul_one]
  congr 1; simpa using stock_sum ok (j+1) (fun _ => 1)

theorem physical_clean (hm : 1 ≤ (M:ℝ)) (ht : 0 < T) (hy : y ∈ stdSimplex ℝ D)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) {p : Full D M (M*T) → Clock.History G D → G → ℝ}
    (hp : ∀ x h, p x h ∈ stdSimplex ℝ G) {z : ℝ} (hzt : z ≤ T) :
    avg (joint (markedLaw M (M*T) y)) (fun x => Clock.physical M P (p x)
      (Slots.mark (fun h => ¬(admissible x ∧ cleanPath x h) ∨ 9*(T:ℝ) ≤ total (pathBudget x) h)) (M*T) []) ≤
      exp (-z)+2*(T:ℝ)/M := by
  let H := M*T
  have mp := zero_lt_one.trans_le hm
  have hh : 0 < H := Nat.mul_pos (by exact_mod_cast mp) ht
  have ht' : (H:ℝ)/M = T := by unfold H; rw [Nat.cast_mul,mul_div_cancel_left₀ _ mp.ne']
  let P₀ := joint (markedLaw M H y)
  have v := joint_mem (marked_mem hm hh hy)
  let f := fun (x : Full D M H) => Slots.mark (fun h : Clock.History G D => ¬(admissible x ∧ cleanPath x h) ∨ 9*(T:ℝ) ≤ total (pathBudget x) h)
  let A := fun x : Full D M H => if admissible x then (0:ℝ) else 1
  let L := fun x : Full D M H => exp (-((T:ℝ)+z))*exp (hazard (fun _ => alive) H x / 4)
  let B := fun x : Full D M H => ∑ j ∈ range H, collision M (removals x (j+1))
  have major (x : Full D M H) : Clock.physical M P (p x) (f x) H [] ≤ L x + (A x + B x) := by
    have hf (h) : f x h ∈ Set.Icc (0:ℝ) 1 := by unfold f Slots.mark; split <;> norm_num
    have b : 0 ≤ B x := sum_nonneg fun j _ => collision_pos ..
    have a : 0 ≤ A x := by unfold A; split <;> norm_num
    have l : 0 ≤ L x := by unfold L; positivity
    have t := (Clock.physical_range M (hp x) hP hm (f x) hf H []).2
    by_cases ok : admissible x
    · by_cases s : hazard (fun _ => alive) H x < 8*T
      · have e (h : Clock.History G D) (len : h.length = H) (clean : cleanPath x h) : f x h = 0 := by
          unfold f Slots.mark; apply if_neg; push Not
          exact ⟨⟨ok,clean⟩,by rw [budget_hazard ok len,ht']; linarith⟩
        exact (trace_price hm hP (hp x) x _ hf e H [] (by simp) trivial).trans (le_add_of_nonneg_of_le l (le_add_of_nonneg_left a))
      · have h : 1 ≤ L x := by unfold L; rw [← exp_add,one_le_exp_iff]; linarith
        exact t.trans (h.trans (le_add_of_nonneg_right (add_nonneg a b)))
    · have h : A x = 1 := if_neg ok
      linarith only [t,h,l,b]
  have a1 : avg P₀ A ≤ (H:ℝ)/(4*(M:ℝ)^3) := marked_doubles hm hh hy
  have a2 : avg P₀ L ≤ exp (-z) := by
    have h := hazard_mgf _ (marked_mem hm hh hy) (fun _ => alive) H mp (fun j lj => by
      rw [stock_mean hm hh hy,min_eq_right (show j+1 ≤ H from lj),Nat.cast_succ])
    rw [ht'] at h; unfold L; rw [avg_scale]; refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
    rw [← exp_add]; congr 1; ring
  have a3 : avg P₀ B ≤ (H:ℝ)*(3/(2*(M:ℝ)^2)) := by
    have eq : avg P₀ B = ∑ j ∈ range H, avg P₀ (fun x => collision M (removals x (j+1))) := by
      simp only [avg,B,mul_sum]; rw [sum_comm]
    rw [eq]; refine (sum_le_sum (fun j hj => collision_rate hm hy (Nat.succ_pos j) (show j+1 ≤ H from mem_range.mp hj))).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  have add (a b : Full D M H → ℝ) : avg P₀ (fun x => a x + b x) = avg P₀ a + avg P₀ b := by simp only [avg,mul_add,sum_add_distrib]
  refine (avg_le v major).trans ?_; rw [add,add]; refine add_le_add a2 ((add_le_add a1 a3).trans ?_)
  unfold H; rw [Nat.cast_mul]; field_simp; linarith only [hm]

#print axioms physical_clean
end
end TransportGame.Pool.Reserve
