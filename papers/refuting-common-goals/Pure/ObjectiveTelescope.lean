import Pure.ObjectiveInitial
import Pure.ObjectiveCascadeDrop

namespace ObjectiveTransport.Triple.CPZProof
open Real Finset
noncomputable section
variable {dim : ℕ}
variable {a d : ℝ} {B : Finset (Flag dim)}

def contacts (B : Finset (Flag dim)) (d : ℝ) :=
  ∑ p ∈ B, ((B.filter (fun q => |offset p q| < d)).card:ℝ)

theorem contacts_nonneg : 0 ≤ contacts B d := by unfold contacts; positivity

theorem terminal_sum (φ : ℝ → ℝ) (top : ∀ t, φ t ≤ 1) (cut : ∀ t, 1 ≤ |t| → φ t = 0)
    (ha : 0 < a) (ad : a ≤ d) : incidenceSum φ B a ≤ contacts B d := by
  refine sum_le_sum fun p _ => ?_
  rw [← sum_boole]
  refine sum_le_sum fun q _ => ?_
  split_ifs with h
  · exact top _
  · exact le_of_eq (cut _ (by rw [abs_div,abs_of_pos ha,one_le_div ha]; exact ad.trans (not_lt.mp h)))

def budget (d : ℝ) := 1 + |log d|/log 2

theorem drop (hd : 0 < d) (da : d < a) (la : a ≤ 1) (I : ℝ → ℝ) :
    ∃ b, d ≤ b ∧ b ≤ a ∧ ∃ e, d/2 ≤ e ∧ e ≤ d ∧
      I a / a ≤ I e / e + budget d * |(I b - 2*I (b/2))/b| := by
  have ha := hd.trans da
  have pos : 0 < log 2 := log_pos (by norm_num)
  let t := (log a-log d)/log 2
  let m := ⌈t⌉₊
  have tp : 0 < t := div_pos (sub_pos.mpr (log_lt_log hd da)) pos
  have low : t ≤ m := Nat.le_ceil t
  have high : (m:ℝ) < t+1 := Nat.ceil_lt_add_one tp.le
  have pm : 0 < m := by exact_mod_cast tp.trans_le low
  let w (j : ℕ) := a/2^j
  have pw (j) : 0 < w j := by unfold w; positivity
  have limit (j) : log (w j) = log a-j*log 2 := by
    unfold w; rw [log_div ha.ne' (by positivity),log_pow]
  have end₁ : d/2 ≤ w m := by
    apply (log_le_log_iff (by positivity) (pw m)).mp; rw [limit,log_div hd.ne' (by norm_num)]
    linarith [(lt_div_iff₀ pos).mp (show (m:ℝ)-1 < t by linarith)]
  have end₂ : w m ≤ d := by
    apply (log_le_log_iff (pw m) hd).mp; rw [limit]; linarith [(div_le_iff₀ pos).mp low]
  let f (i : ℕ) := I (w i)/w i
  obtain ⟨j,hj,maxi⟩ := exists_max_image (range m) (fun i => f i-f (i+1)) (nonempty_range_iff.mpr pm.ne')
  have h := mem_range.mp hj
  have lb : d ≤ w j := by
    apply (log_le_log_iff hd (pw j)).mp; rw [limit]
    have jle : (j:ℝ)+1 ≤ m := by exact_mod_cast h
    linarith [(lt_div_iff₀ pos).mp (show (j:ℝ) < t by linarith)]
  have ub : w j ≤ a := div_le_self ha.le (one_le_pow₀ (by norm_num))
  have sum := sum_le_card_nsmul (range m) (fun i => f i - f (i+1)) _ maxi
  rw [sum_range_sub',card_range,nsmul_eq_mul] at sum
  have st : f 0 = I a/a := by simp [f,w]
  have en : f m = I (w m)/w m := rfl
  have diff : f j - f (j+1) = (I (w j)-2*I (w j/2))/w j := by
    have eq : w (j+1) = w j/2 := by simp [w,pow_succ]; ring
    simp only [f,eq]; field_simp
  have bound : (m:ℝ) ≤ budget d := by
    unfold budget; have l := log_nonpos ha.le la
    linarith [show t ≤ |log d|/log 2 by apply div_le_div_of_nonneg_right _ pos.le; linarith [neg_le_abs (log d)]]
  refine ⟨w j,lb,ub,w m,end₁,end₂,?_⟩; rw [← diff]
  linarith [mul_le_mul (le_abs_self (f j - f (j+1))) bound (Nat.cast_nonneg (α := ℝ) m) (abs_nonneg _)]

variable [NeZero dim]

theorem mass_one {S : Finset (Flag dim)} (ne : S.Nonempty) {u v w : ℝ} (r : Radius u v w) :
    1 ≤ mass S u v w := by
  obtain ⟨p,hp⟩ := ne
  apply le_trans _ (cell_le S r p)
  exact_mod_cast (show 1 ≤ degree S (label u v w) p from card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)

def penalty (dim : ℕ) (C : ℝ) (k : ℕ) (d : ℝ) := 16 + 4*(budget d)^2*C*(1+|log d|)^k*(30^(2*dim+1)*4*4^dim)^2

theorem penalty_pos (dim : ℕ) {C : ℝ} (h : 0 < C) (k : ℕ) (d : ℝ) : 0 < penalty dim C k d := by
  unfold penalty; positivity

theorem terminal {A M u w H : ℝ} {S : Finset (Flag dim)} (ne : S.Nonempty) (hu : 0 < u) (hw : 0 < w)
    (hd : 0 < d) (nn : 0 ≤ A) (h : A ≤ 4*M*H/√(d^dim)/d)
    {C : ℝ} (hc : 0 < C) (k : ℕ) :
    A^2 * d^(dim+2) ≤ H^2 * penalty dim C k d * M^2 * MP S u w d * ML S u w d := by
  have one : 1 ≤ MP S u w d := mass_one ne (radius_p hu hw hd)
  have two : 1 ≤ ML S u w d := mass_one ne (radius_l hu hw hd)
  have hp : 16 ≤ penalty dim C k d := by unfold penalty; exact le_add_of_nonneg_right (by positivity)
  have R := Real.sqrt_pos.mpr (pow_pos hd dim)
  have s := pow_le_pow_left₀ (mul_nonneg (mul_nonneg nn hd.le) R.le) ((le_div_iff₀ R).mp ((le_div_iff₀ hd).mp h)) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at s
  calc
    _ ≤ 16*H^2*M^2 := by rw [pow_add]; linarith only [s]
    _ ≤ H^2 * penalty dim C k d * M^2 := by rw [mul_comm (16:ℝ)]; gcongr
    _ ≤ _ := by rw [mul_assoc _ (MP ..)]; exact le_mul_of_one_le_right
                  (by have := penalty_pos dim hc k d; positivity) (one_le_mul_of_one_le_of_one_le one two)

def terminalBox (S : Finset (Flag dim)) (u w d : ℝ) (o : Flag dim) :=
  contacts ((S.filter (box u (u*w) w o)).image (zoom o u w)) d

theorem transfer_or_contacts :
    ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ (S : Finset (Flag dim)) (u w a d H : ℝ), S.Nonempty →
      0 < u → 0 < w → 0 < d → d < a → a ≤ 1 → 1 ≤ H →
      Rich S H (a*u) (a*(u*w)) w → Rich S H u (a*(u*w)) (a*w) →
      (∃ o, mass S u (u*w) w * MP S u w a * ML S u w a * d ≤
        (30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*a * (4*terminalBox S u w d o)) ∨
      ∃ b z, d ≤ b ∧ b ≤ 1 ∧ d ≤ z ∧ z ≤ 1 ∧ z*b ≤ a ∧ (MP S u w a * ML S u w a)^2 * b^(dim+2) ≤
        ((30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*a)^2 * H^2 * penalty dim C k d * MP S u w b * ML S u w b * z^2 := by
  obtain ⟨D,k,hD,hi⟩ := cascade_drop dim
  let C := max (D^2) D
  have hc : 0 < C := hD.trans_le (le_max_right ..)
  let φ := HL.bump.toFun
  have n : ∀ x, 0 ≤ φ x := HL.bump.nonneg'
  have top : ∀ x, φ x ≤ 1 := fun _ => HL.bump.le_one
  have z : ∀ x, |x| ≤ 1/16 → φ x = 1 := by
    intro x hx; apply HL.bump.one_of_mem_closedBall
    simpa [HL.bump,Metric.mem_closedBall,Real.dist_eq] using hx
  have cut : ∀ x, 1 ≤ |x| → φ x = 0 := fun x hx => HL.bumpOut x (by linarith)
  refine ⟨C,k,hc,?_⟩
  intro S u w a d H ne hu hw hd da la oh rp rl
  have ph := zero_lt_one.trans_le oh
  have ha := hd.trans da
  obtain ⟨B,unit,⟨o,eq⟩,card,bounds,st⟩ := start hu hw ha la ph rp rl φ n z
  let M := mass S u (u*w) w
  let I := incidenceSum φ B
  let A := I a / a
  have hm : 0 < M := mass_pos ne ⟨hu,mul_pos hu hw,hw,le_rfl⟩
  have nn : 0 ≤ A := div_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => n _))) ha.le
  have startA : M * (MP S u w a * ML S u w a) ≤ (30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*a*A := by
    rw [show ((30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*a)*A = (30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*I a by
      unfold A; field_simp,← mul_assoc]; exact st
  by_cases h : A*d ≤ 4*contacts B d
  · left; refine ⟨o,?_⟩
    have f := mul_le_mul_of_nonneg_left h (show 0 ≤ (30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*a by
      have : 0 ≤ MJ S u w a := mass_nonneg ..; positivity)
    have r := mul_le_mul_of_nonneg_right startA hd.le
    rw [eq] at f; unfold terminalBox; unfold M at r
    linarith only [r,f]
  right
  suffices goal : ∃ b z, d ≤ b ∧ b ≤ 1 ∧ d ≤ z ∧ z ≤ 1 ∧ z*b ≤ a ∧ A^2*b^(dim+2) ≤ H^2*penalty dim C k d*M^2*MP S u w b*ML S u w b*z^2 by
    obtain ⟨b,z,db,lb,dz,lz,za,good⟩ := goal
    refine ⟨b,z,db,lb,dz,lz,za,?_⟩
    have s := pow_le_pow_left₀ (mul_nonneg hm.le (mul_nonneg (mass_nonneg ..) (mass_nonneg ..))) startA 2
    apply le_of_mul_le_mul_left _ (pow_pos hm 2)
    calc
      _ = (M * (MP S u w a * ML S u w a))^2 * b^(dim+2) := by ring
      _ ≤ _ := by
        have t := mul_le_mul_of_nonneg_right s (pow_nonneg (hd.trans_le db).le (dim+2))
        have j := mul_le_mul_of_nonneg_left good (sq_nonneg ((30^(2*dim+1)*4^(2*dim+1)) * H^2 * MJ S u w a*a))
        unfold MP ML at *; linarith only [t,j]
  obtain ⟨b,db,ba,e,de,ed,g⟩ := drop hd da la I
  have hb := hd.trans_le db; have lb := ba.trans la
  have he : 0 < e := by linarith
  have ie : I e / e ≤ 2*contacts B d/d := by
    have le : I e ≤ contacts B d := terminal_sum φ top cut he ed
    rw [div_le_div_iff₀ he hd]
    linarith [mul_le_mul_of_nonneg_right le hd.le,mul_le_mul_of_nonneg_left de (contacts_nonneg (B := B) (d := d))]
  have lower : A ≤ 2 * budget d * |(I b - 2*I (b/2))/b| := by
    have str : 2*contacts B d/d < A/2 := (div_lt_iff₀ hd).mpr (by linarith)
    change A ≤ _ at g; linarith
  let G := |I b/b - I (b/2)/(b/2)|
  have power : A^2 ≤ (2*budget d)^2*G^2 := by
    rw [← mul_pow]; apply pow_le_pow_left₀ nn
    apply lower.trans_eq; unfold G
    rw [div_div_eq_mul_div,sub_div,mul_comm (I (b/2))]
  let Q : ℝ := 30^(2*dim+1)*4*4^dim
  have cost : ∃ t z, d ≤ t ∧ t ≤ 1 ∧ d ≤ z ∧ z ≤ 1 ∧ z*t ≤ a ∧
      G^2*t^(dim+2) ≤ C*(1+|log d|)^k*M^2*(Q*MP S u w t)*(Q*ML S u w t)*z^2 := by
    rcases hi B M d b a (fun t => Q*MP S u w t) (fun t => Q*ML S u w t) unit card hd db ba la
      (fun t dt _ p => (bounds t (hd.trans_le dt) p).1) (fun t dt _ p => (bounds t (hd.trans_le dt) p).2)
      with sm|⟨t,dt,lt,bt,big⟩
    · refine ⟨1,a,da.le.trans la,le_rfl,da.le,la,by simp,?_⟩
      have q : 1 ≤ Q := by
        unfold Q; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_pow₀ (by norm_num))
      have f : D^2 ≤ C*(1+|log d|)^k*Q^2 := by
        apply (show D^2 ≤ C from le_max_left ..).trans
        exact (le_mul_of_one_le_right hc.le (one_le_pow₀ (by simp : (1:ℝ) ≤ 1+|log d|))).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ q))
      have j := mul_le_mul_of_nonneg_right f (show 0 ≤ a^2*M^4 by positivity)
      rw [one_pow,mul_one,MP,ML,one_mul,one_mul,one_mul]
      change G^2 ≤ C*(1+|log d|)^k*M^2*(Q*M)*(Q*M)*a^2
      exact (pow_le_pow_left₀ (abs_nonneg _) sm 2).trans (by linarith only [j])
    · have ht := hd.trans_le dt
      refine ⟨t,b/t,dt,lt,?_,(div_le_one ht).mpr bt,by rw [div_mul_cancel₀ _ ht.ne']; exact ba,?_⟩
      · exact db.trans ((le_div_iff₀ ht).mpr (mul_le_of_le_one_right hb.le lt))
      have mp : 0 ≤ MP S u w t := mass_nonneg ..; have ml : 0 ≤ ML S u w t := mass_nonneg ..
      apply big.trans
      change D*(1+|log d|)^k*(b/t)^2*M^2*(Q*MP S u w t)*(Q*ML S u w t) ≤ _
      have v := mul_le_mul_of_nonneg_right (show D ≤ C from le_max_right ..)
        (show 0 ≤ (1+|log d|)^k*(b/t)^2*M^2*(Q*MP S u w t)*(Q*ML S u w t) by unfold Q; positivity)
      linarith only [v]
  obtain ⟨t,z,dt,lt,dz,lz,za,good⟩ := cost
  refine ⟨t,z,dt,lt,dz,lz,za,?_⟩
  have mp : 0 ≤ MP S u w t := mass_nonneg ..; have ml : 0 ≤ ML S u w t := mass_nonneg ..
  have p := mul_le_mul_of_nonneg_right power (pow_nonneg (hd.trans_le dt).le (dim+2))
  have j := mul_le_mul_of_nonneg_left good (sq_nonneg (2*budget d))
  have hpen : penalty dim C k d ≤ H^2 * penalty dim C k d :=
    le_mul_of_one_le_left (penalty_pos dim hc k d).le (one_le_pow₀ oh)
  have fee := mul_le_mul_of_nonneg_right hpen (show 0 ≤ M^2*MP S u w t*ML S u w t*z^2 by positivity)
  have base : 0 ≤ M^2*MP S u w t*ML S u w t*z^2 := by positivity
  unfold Q at j; unfold penalty at fee ⊢
  linarith only [p,j,fee,base]

omit [NeZero dim] in
theorem sparse_terminal {S : Finset (Flag dim)} {u w H : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hd : 0 < d) (ld : d ≤ 1) (ph : 0 < H) (lu : u ≤ 1) (lw : w ≤ 1)
    (sep : Sparse S (d*(u*w)) H) (m : Flag dim) : terminalBox S u w d m ≤ mass S u (u*w) w * (H/√(d^dim)) := by
  let T := S.filter (box u (u*w) w m)
  let g := zoom m u w
  let B := T.image g
  have ts : T ⊆ S := filter_subset _ _
  have card : (B.card:ℝ) ≤ mass S u (u*w) w := by
    unfold B; rw [card_image_of_injective _ (zoom_inj hu hw m)]; exact count_le S _ _ _ m
  apply le_trans _ (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ H/√(d^dim)))
  rw [← nsmul_eq_mul,← sum_const]; apply sum_le_sum
  intro p hp
  have rt : 0 < √(d^dim) := by positivity
  rw [le_div_iff₀ rt]; apply le_of_sq_le_sq _ ph.le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have iso : ∀ p ∈ B, ((B.filter (fun q => |offset p q| < d)).card:ℝ)^2 * d^dim ≤ H^2 := by
    intro p hp
    obtain ⟨p,pt,rfl⟩ := mem_image.mp hp
    have h := sep u w hu hw lu lw (mul_le_of_le_one_left (by positivity) ld) m p (ts pt) (mem_filter.mp pt).2
    rw [mul_div_cancel_right₀ _ (mul_pos hu hw).ne'] at h
    apply le_trans _ h
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ?_) 2) (by positivity)
    refine le_trans (card_le_card (t := (S.filter (fun q => box u (u*w) w m q ∧ |offset p q| < d*(u*w))).image g) ?_) card_image_le
    intro q hq
    obtain ⟨hq,dist⟩ := mem_filter.mp hq
    obtain ⟨q,qt,rfl⟩ := mem_image.mp hq
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨ts qt,(mem_filter.mp qt).2,?_⟩,rfl⟩
    unfold g at dist
    rw [zoom_dist hu hw,abs_div,abs_of_pos (mul_pos hu hw),div_lt_iff₀ (mul_pos hu hw)] at dist
    exact dist
  exact iso p hp

theorem transfer_drop :
    ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ (S : Finset (Flag dim)) (u w a d H : ℝ), S.Nonempty →
      0 < u → 0 < w → 0 < d → d < a → a ≤ 1 → 1 ≤ H → u ≤ 1 → w ≤ 1 →
      Rich S H (a*u) (a*(u*w)) w → Rich S H u (a*(u*w)) (a*w) → Sparse S (d*(u*w)) H →
      ∃ b z, d ≤ b ∧ b ≤ 1 ∧ d ≤ z ∧ z ≤ 1 ∧ z*b ≤ a ∧ (MP S u w a * ML S u w a)^2 * b^(dim+2) ≤
        ((30^(2*dim+1)*4^(2*dim+1))*H^2*MJ S u w a*a)^2 * H^2 * penalty dim C k d * MP S u w b * ML S u w b * z^2 := by
  obtain ⟨C,k,hc,trans⟩ := transfer_or_contacts (dim := dim)
  refine ⟨C,k,hc,?_⟩
  intro S u w a d H ne hu hw hd da la oh lu lw rp rl sep
  rcases trans S u w a d H ne hu hw hd da la oh rp rl with ⟨o,raw⟩|ok
  · have ld := da.le.trans la
    refine ⟨d,1,le_rfl,ld,ld,le_rfl,by simpa using da.le,?_⟩
    let A := (30^(2*dim+1)*4^(2*dim+1):ℝ)*H^2*MJ S u w a*a
    let M := mass S u (u*w) w
    have pm : 0 < M := mass_pos ne ⟨hu,by positivity,hw,le_rfl⟩
    have ph := zero_lt_one.trans_le oh
    have ha := hd.trans da
    have pa : 0 ≤ A := by unfold A; have : 0 ≤ MJ S u w a := mass_nonneg ..; positivity
    have t := mul_le_mul_of_nonneg_left (sparse_terminal hu hw hd ld ph lu lw sep o) pa
    have u₁ : MP S u w a * ML S u w a ≤ 4*A*H/√(d^dim)/d := by
      have rt : 0 < √(d^dim) := by positivity
      rw [le_div_iff₀ hd]; apply le_of_mul_le_mul_left _ pm
      change M * MP S u w a * ML S u w a * d ≤ A * (4 * terminalBox S u w d o) at raw
      change A * _ ≤ A * (M * (H/√(d^dim))) at t
      rw [div_eq_mul_inv] at t ⊢; linarith only [raw,t]
    have res := terminal ne hu hw hd (mul_nonneg (mass_nonneg ..) (mass_nonneg ..)) u₁ hc k
    rw [one_pow,mul_one]; unfold A at res; unfold MP ML at res ⊢; linarith only [res]
  · exact ok

#print axioms transfer_or_contacts
#print axioms drop
#print axioms transfer_drop
end
end ObjectiveTransport.Triple.CPZProof
