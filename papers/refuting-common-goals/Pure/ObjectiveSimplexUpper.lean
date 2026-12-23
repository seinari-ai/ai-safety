import Pure.ObjectiveSimplexGrid
import Pure.ObjectiveDomination

/-! A panel with large rejection certificates supplies a large finite packing
of affine wedges. No conditioning assumption on the two slopes is needed. -/
namespace ObjectiveTransport.Simplex
open Finset Real Filter Topology
noncomputable section
variable {n m k N : ℕ} {p : Vec n} {e r : ℝ}

/-- Each private point has a through-plane normal v and a second affine
form, equal to e at the point. All other points lie in the double wedge. -/
def Wedges (P : Finset (Vec n)) (e r : ℝ) := ∀ p ∈ P,
  ∃ u v : Vec n, (∀ i, |u i| ≤ 1) ∧ (∀ i, |v i| ≤ 1) ∧
    ∀ q ∈ P, p ≠ q → |e + dot u (q-p)| < r + |dot v (q-p)|

def WedgeBound (n : ℕ) (e r : ℝ) (N : ℕ) := ∀ P : Finset (Vec n),
  (∀ p ∈ P, ∀ i, |p i| ≤ 1) → Wedges P e r → P.card ≤ N

def WedgeExponent (n : ℕ) := ∀ b : ℝ, ((n:ℝ)+1)/2 < b →
  ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ N : ℕ, 0 < N ∧ WedgeBound n e (e/1000) N ∧ log N ≤ b*log e⁻¹

theorem normalForm {z : Law n} {y : ℝ} (hz : z ∈ cube n) (he : 0 < e)
    (peak : e ≤ |pred z p-y|) : ∃ u : Vec n, (∀ i, |u i| ≤ 1) ∧
    ∀ q, (pred z q-y)*e = (pred z p-y)*(e+dot u (q-p)) := by
  let a := pred z p-y
  have pos : 0 < |a| := he.trans_le peak
  refine ⟨fun i => (z.1 i-z.2)*e/a,fun i => ?_,fun q => ?_⟩
  · obtain ⟨l,h⟩ := hz.1 i; obtain ⟨t,b⟩ := hz.2
    rw [abs_div,abs_mul,abs_of_pos he,div_le_one pos]
    exact (mul_le_of_le_one_left he.le (abs_le.mpr ⟨by linarith,by linarith⟩)).trans peak
  · have lin : a * dot (fun i => (z.1 i-z.2)*e/a) (q-p) = (pred z q-pred z p)*e := by
      rw [dot,pred_sub,Finset.mul_sum,Finset.sum_mul]; apply sum_congr rfl
      intro i _; rw [Pi.sub_apply,← mul_assoc,mul_div_cancel₀ _ (abs_pos.mp pos)]; ring
    rw [mul_add,lin]; ring

private theorem awayPair {a b c d x y : ℝ} (he : 0 < e) (hr : 0 < r)
    (s : (e ≤ a ∧ e ≤ b) ∨ (a ≤ -e ∧ b ≤ -e)) (cx : c*e = a*x) (dy : d*e = b*y)
    (far : (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r)) :
    (r ≤ c ∧ r ≤ d) ∨ (c ≤ -r ∧ d ≤ -r) := by
  rcases s with ⟨l,h⟩|⟨l,h⟩ <;> rcases far with ⟨u,v⟩|⟨u,v⟩
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith
  · right; constructor <;> nlinarith
  · left; constructor <;> nlinarith

theorem wedge {w : Row n} (he : 0 < e) (hr : 0 < r) (peak : w.away e p) :
    ∃ u v : Vec n, (∀ i, |u i| ≤ 1) ∧ (∀ i, |v i| ≤ 1) ∧
      ∀ q, ¬ w.away r q → |e+dot u (q-p)| < r+|dot v (q-p)| := by
  have ap := peak _ (left_mem_segment ℝ _ _); have bp := peak _ (right_mem_segment ℝ _ _)
  obtain ⟨a,ha,ea⟩ := normalForm w.left he ap
  obtain ⟨b,hb,eb⟩ := normalForm w.right he bp
  have miss : ¬ w.fits p := by
    rintro ⟨z,hz,eq⟩; have t := peak z hz; rw [eq,sub_self,abs_zero] at t; exact he.not_ge t
  rw [w.exact] at miss
  have s : (e ≤ pred w.a p-w.y ∧ e ≤ pred w.b p-w.y) ∨
      (pred w.a p-w.y ≤ -e ∧ pred w.b p-w.y ≤ -e) := by
    rcases le_abs.mp ap with u|u <;> rcases le_abs.mp bp with v|v
    · exact Or.inl ⟨u,v⟩
    · exact (miss ⟨min_le_of_right_le (by linarith),le_max_of_le_left (by linarith)⟩).elim
    · exact (miss ⟨min_le_of_left_le (by linarith),le_max_of_le_right (by linarith)⟩).elim
    · exact Or.inr ⟨by linarith,by linarith⟩
  let u : Vec n := fun i => (a i+b i)/2
  let v : Vec n := fun i => (a i-b i)/2
  refine ⟨u,v,fun i => ?_,fun i => ?_,fun q bad => ?_⟩
  · unfold u; exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (ha i)).1,(abs_le.mp (ha i)).2,(abs_le.mp (hb i)).1,(abs_le.mp (hb i)).2])
  · unfold v; exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (ha i)).1,(abs_le.mp (ha i)).2,(abs_le.mp (hb i)).1,(abs_le.mp (hb i)).2])
  by_contra! h; apply bad; intro z hz
  have l : dot u (q-p)+dot v (q-p) = dot a (q-p) := by
    rw [dot,dot,dot,← sum_add_distrib]; apply sum_congr rfl; intro i _; unfold u v; ring
  have t : dot u (q-p)-dot v (q-p) = dot b (q-p) := by
    rw [dot,dot,dot,← sum_sub_distrib]; apply sum_congr rfl; intro i _; unfold u v; ring
  have mem : pred z q ∈ (fun x => pred x q) '' w.laws := ⟨z,hz,rfl⟩
  rw [w.image] at mem
  have d := le_abs_self (dot v (q-p)); have f := neg_le_abs (dot v (q-p))
  have far : (r ≤ e+dot a (q-p) ∧ r ≤ e+dot b (q-p)) ∨
      (e+dot a (q-p) ≤ -r ∧ e+dot b (q-p) ≤ -r) := by
    rcases le_abs.mp h with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  rcases awayPair he hr s (ea q) (eb q) far with ⟨x,y⟩|⟨x,y⟩
  · have low := (le_min (show w.y+r ≤ pred w.a q by linarith) (show w.y+r ≤ pred w.b q by linarith)).trans mem.1
    exact le_abs.mpr (Or.inl (by linarith))
  · have hi := mem.2.trans (max_le (show pred w.a q ≤ w.y-r by linarith) (show pred w.b q ≤ w.y-r by linarith))
    exact le_abs.mpr (Or.inr (by linarith))

theorem segment_upper (hr : 0 < r) (re : r ≤ e) (cap : WedgeBound n e r N)
    (pm : 0 < m) (meshroom : 4*(n:ℝ) ≤ (m:ℝ)*r) (size : (m+1)^n < 2^k) :
    worst n e ≤ 2*N*k := by
  classical
  apply csSup_le'; apply count_le
  intro X _ f margin
  obtain ⟨S,b,valid,cover⟩ := mesh pm meshroom
  obtain ⟨x,_⟩ := margin 0 (by simp [simplex])
  let : Nonempty X := ⟨x⟩
  choose! g hg using fun p hp => margin p (valid p hp)
  let R (p q : Vec n) := p = q ∨ (f (g p)).away r q
  have pack (U : Finset (Vec n)) (us : U ⊆ S) (ind : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ R i j) : U.card ≤ N := by
    apply cap U (fun p hp i => by
      have v := valid p (us hp); rw [abs_of_nonneg (v.1 i)]; exact coord v i)
    intro p hp
    obtain ⟨u,v,h,t,l⟩ := wedge (hr.trans_le re) hr (hg p (us hp))
    exact ⟨u,v,h,t,fun q hq ne => l q fun m => ind p hp q hq ne (Or.inr m)⟩
  obtain ⟨T,ts,tc,dom⟩ := Triple.dominationSharp R (fun _ => Or.inl rfl) S N k (b.trans_lt size) pack
  refine ⟨T.image g,card_image_le.trans tc,?_⟩
  rintro ⟨q,hq,fit⟩
  obtain ⟨p,hp,close⟩ := cover q hq
  obtain ⟨t,ht,h⟩ := dom p hp
  obtain ⟨z,hz,eq⟩ := fit _ (mem_image_of_mem g ht)
  have away : (f (g t)).away r p := h.elim (fun eq z hz => re.trans (eq ▸ hg t (ts ht) z hz)) id
  have fail := Row.move away close z hz; rw [eq,sub_self,abs_zero] at fail; linarith

#print axioms wedge
#print axioms segment_upper
end
end ObjectiveTransport.Simplex
