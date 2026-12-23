import Pure.ObjectiveZoom

namespace ObjectiveTransport.Triple.CPZProof
open Finset
noncomputable section
variable {k : ℕ} [NeZero k]
variable {u w a δ H : ℝ} {p q o : Flag k} {S T : Finset (Flag k)}

def MP (S : Finset (Flag k)) (u w a : ℝ) := mass S (a*u) (a*(u*w)) w
def ML (S : Finset (Flag k)) (u w a : ℝ) := mass S u (a*(u*w)) (a*w)
def MJ (S : Finset (Flag k)) (u w a : ℝ) := mass S (a*u) (a*(u*w)) (a*w)

theorem start (hu : 0 < u) (hw : 0 < w) (ha : 0 < a) (la : a ≤ 1) (pos : 0 < H)
    (r : Rich S H (a*u) (a*(u*w)) w) (l : Rich S H u (a*(u*w)) (a*w))
    (φ : ℝ → ℝ) (n : ∀ t, 0 ≤ φ t) (z : ∀ t, |t| ≤ 1/16 → φ t = 1) :
    ∃ B : Finset (Flag k), (∀ p ∈ B, p.unit) ∧
      (∃ o, B = (S.filter (box u (u*w) w o)).image (zoom o u w)) ∧ (B.card:ℝ) ≤ mass S u (u*w) w ∧
      (∀ b : ℝ, 0 < b → ∀ p : Flag k, (count B b (4*b) 4 p:ℝ) ≤ (30^(2*k+1)*4*4^k) * MP S u w b ∧
        (count B 4 (4*b) b p:ℝ) ≤ (30^(2*k+1)*4*4^k) * ML S u w b) ∧
      mass S u (u*w) w * MP S u w a * ML S u w a ≤
        (30^(2*k+1)*4^(2*k+1)) * H^2 * MJ S u w a * incidenceSum φ B a := by
  have rv : Radius u (u*w) w := ⟨hu,by positivity,hw,le_rfl⟩
  have ri : Radius (u/4) (u*w/4) (w/4) := ⟨by positivity,by positivity,by positivity,by linarith [mul_pos hu hw]⟩
  obtain ⟨m,he⟩ := attained S (u/4) (u*w/4) (w/4)
  let E := S.filter (box (u/4) (u*w/4) (w/4) m)
  let T := S.filter (box u (u*w) w m)
  let g := zoom m u w
  let F (p q : Flag k) := φ (offset (g q) (g p) / a)
  have es : E ⊆ S := filter_subset _ _; have ts : T ⊆ S := filter_subset _ _
  have rp := radius_p hu hw ha; have rl := radius_l hu hw ha
  have au := mul_le_of_le_one_left hu.le la; have aw := mul_le_of_le_one_left hw.le la
  have av := mul_le_of_le_one_left (mul_pos hu hw).le la
  have inside (o) (ho : o ∈ E) (p) (hp : p ∈ S)
      (h : fine (a*u) (a*(u*w)) w o = fine (a*u) (a*(u*w)) w p ∨
        fine u (a*(u*w)) (a*w) o = fine u (a*(u*w)) (a*w) p) : p ∈ T := by
    refine mem_filter.mpr ⟨hp,inner hu hw (mem_filter.mp ho).2 ?_⟩
    rcases h with h|h
    · exact box_mono (by linarith) (by linarith) le_rfl (fine_box rp h)
    · exact box_mono le_rfl (by linarith) (by linarith) (fine_box rl h)
  have hit (o) (_ : o ∈ E) (p) (_ : p ∈ T) (q) (_ : q ∈ T)
      (i : fine (a*u) (a*(u*w)) w o = fine (a*u) (a*(u*w)) w p)
      (j : fine u (a*(u*w)) (a*w) o = fine u (a*(u*w)) (a*w) q) : 1 ≤ F p q := by
    apply ge_of_eq; apply z; unfold g
    rw [zoom_dist hu hw,abs_div,abs_div,abs_of_pos ha,abs_of_pos (mul_pos hu hw),
      div_le_iff₀ ha,div_le_iff₀ (mul_pos hu hw)]
    linarith [cross rv ha la ha la (fine_box rp i) (fine_box rl j),mul_pos ha (mul_pos hu hw)]
  have main := overlap rp rl pos r l es ts inside F (fun _ _ _ _ => n _) hit
  rw [min_eq_left au,min_self,min_eq_right aw] at main
  have inj : Function.Injective g := zoom_inj hu hw m
  refine ⟨T.image g,?_,?_,?_,fun b hb => zoom_bounds hu hw m ts hb,?_⟩
  · intro p hp; obtain ⟨p,pt,rfl⟩ := mem_image.mp hp
    simp only [Flag.unit,g,zoom,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul,abs_div,abs_of_pos hu,abs_of_pos hw,abs_of_pos (mul_pos hu hw),
      div_le_iff₀ hu,div_le_iff₀ hw,div_le_iff₀ (mul_pos hu hw),one_mul]
    exact (mem_filter.mp pt).2
  · exact ⟨m,rfl⟩
  · rw [card_image_of_injective _ inj]; exact count_le S _ _ _ m
  · have eq : incidenceSum φ (T.image g) a = ∑ p ∈ T, ∑ q ∈ T, F p q := by
      unfold incidenceSum; simp_rw [sum_image inj.injOn]; exact sum_comm
    have lim := mass_grow S ri rv (by linarith) (by linarith [mul_pos hu hw]) (by linarith)
    rw [div_div_eq_mul_div,div_div_eq_mul_div (u*w),div_div_eq_mul_div w,
      mul_div_cancel_left₀ _ hu.ne',mul_div_cancel_left₀ _ (mul_pos hu hw).ne',mul_div_cancel_left₀ _ hw.ne',he] at lim
    have bd : mass S u (u*w) w ≤ (30^(2*k+1)*4^(2*k+1)) * E.card := by
      rw [show (4:ℝ)^(2*k+1) = 4^k*4^k*4 by rw [show 2*k+1 = k+k+1 by omega,pow_succ,pow_add]]
      unfold E; unfold count at lim; linarith
    rw [eq]; unfold MP ML MJ
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bd (mass_nonneg ..)) (mass_nonneg ..))
    simp only [mul_assoc] at main ⊢; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left main (by positivity)) (by positivity)

#print axioms start
end
end ObjectiveTransport.Triple.CPZProof
