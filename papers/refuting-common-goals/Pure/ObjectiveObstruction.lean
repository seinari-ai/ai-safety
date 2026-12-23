import Pure.ObjectiveMoving
import Pure.ObjectiveRegularize
import Pure.ObjectiveBranchEffective
import Pure.ObjectiveExtraction
import Pure.ObjectiveOrientation

/-! Sparse configurations make an effective triple impossible. The
obstructing scale and its gain both have finite exponents; their sum is
bounded below by the requested exponent. -/
namespace ObjectiveTransport.Triple.CPZProof
open Filter Real Topology
noncomputable section
variable {dim : ℕ} [NeZero dim]
variable {F : Net dim} {d x y t s : ℝ} {f : Profile}

def Sample.P (i : Sample dim) (x y b : ℝ) := MP i.S (rad i.R x) (rad i.R y) b
def Sample.L (i : Sample dim) (x y b : ℝ) := ML i.S (rad i.R x) (rad i.R y) b
def Sample.J (i : Sample dim) (x y b : ℝ) := MJ i.S (rad i.R x) (rad i.R y) b

def Tested (C : ℝ) (k : ℕ) (x y t : ℝ) (i : Sample dim) (b z : ℝ) :=
  let a := rad i.R t
  let e := rad i.R (1-x-y)
  e ≤ b ∧ b ≤ 1 ∧ e ≤ z ∧ z ≤ 1 ∧ z*b ≤ a ∧ (i.P x y a * i.L x y a)^2*b^(dim+2) ≤
    ((30^(2*dim+1)*4^(2*dim+1))*i.H^2*i.J x y a*a)^2 * i.H^2 * penalty dim C k e * i.P x y b * i.L x y b * z^2

theorem Large.tested (l : Large F d) (sep : ∀ᶠ i in along F, Sparse i.S (rad i.R 1) i.H) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (h : x+y+t < 1) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ b z : Sample dim → ℝ, 0 < C ∧ ∀ᶠ i in along F, Tested C k x y t i (b i) (z i) := by
  obtain ⟨C,k,hc,T⟩ := transfer_drop (dim := dim)
  have e : ∀ᶠ i in along F, ∃ b z, Tested C k x y t i b z := by
    filter_upwards [sep,l.loss.pos,l.rich (x+t) y (x+y+t) (by unfold D; split_ands <;> linarith),
      l.rich x (y+t) (x+y+t) (by unfold D; split_ands <;> linarith)] with i iso pos p q
    have c : rad i.R (1-x-y) * (rad i.R x * rad i.R y) = rad i.R 1 := by
      rw [← rad_add,← rad_add]; congr 1; ring
    have a : rad i.R (x+y+t) = rad i.R t * (rad i.R x*rad i.R y) := by
      rw [rad_add,rad_add,mul_comm]
    unfold Sample.rich at p q
    rw [a,rad_add,mul_comm (rad i.R x) (rad i.R t)] at p
    rw [a,rad_add,mul_comm (rad i.R y) (rad i.R t)] at q
    exact T i.S (rad i.R x) (rad i.R y) (rad i.R t) (rad i.R (1-x-y)) i.H i.ne (rad_pos ..)
      (rad_pos ..) (rad_pos ..) (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) i.pos))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) i.pos.le)) i.one
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) i.pos.le))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) i.pos.le)) p q (c.symm ▸ iso)
  obtain ⟨u,hu⟩ := eventually_choose (p := fun i q => Tested C k x y t i q.1 q.2)
    (α := ℝ × ℝ) (e.mono fun _ ⟨a,b,h⟩ => ⟨(a,b),h⟩)
  exact ⟨C,k,fun i => (u i).1,fun i => (u i).2,hc,hu⟩

theorem Models.obstruct (m : Models F d f) (l : Large F d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (h : x+y+t < 1)
    (eff : ∀ s j : ℝ, 0 ≤ s → 0 ≤ j → t ≤ s+j → s ≤ 1-x-y →
      0 < initial (balance dim f) t x y + error (balance dim f) s x y + 1/dim*j)
    (test : ∃ C : ℝ, ∃ k : ℕ, ∃ b z : Sample dim → ℝ, 0 < C ∧ ∀ᶠ i in along F, Tested C k x y t i (b i) (z i)) : False := by
  obtain ⟨C,k,b,z,hc,e⟩ := test
  obtain ⟨s,hs,sl,r⟩ := tested_rate (b := b) (x := x) (y := y) (e.mono (fun _ h => ⟨h.1,h.2.1⟩))
  obtain ⟨v,hv,_,rz⟩ := tested_rate (b := z) (x := x) (y := y) (e.mono (fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩))
  have ts := (rz.mul r).le (rate_rad F t) (e.mono (fun _ h => h.2.2.2.2.1))
  obtain ⟨pa,la⟩ := m.pair l (rate_rad F t) hx hy ht.le h.le
  obtain ⟨pb,lb⟩ := m.pair l r hx hy hs (by linarith)
  have j : Rate F (fun i => i.J x y (rad i.R t)) (d-f (x+t) (y+t) (x+y+t)) := by
    apply (m (x+t) (y+t) (x+y+t) (by unfold D; split_ands <;> linarith)).congr
    filter_upwards with i; simp only [Sample.J,Sample.m,MJ,rad_add]; ring_nf
  have L := ((pa.mul la).pow 2).mul (r.pow (dim+2))
  have A := (((l.const (by positivity : (0:ℝ)<(30^(2*dim+1)*4^(2*dim+1)))).mul (l.loss.pow 2)).mul j).mul (rate_rad F t)
  have R := ((((A.pow 2).mul (l.loss.pow 2)).mul (l.penalty hc k (1-x-y))).mul pb).mul lb
  have comp := L.le (R.mul (rz.pow 2)) (e.mono (fun _ h => h.2.2.2.2.2))
  have contra := eff s v hs hv (by linarith) sl
  have pos : 0 < (dim:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne dim))
  unfold initial error face balance at contra
  unfold face at comp; push_cast at comp
  field_simp at contra
  linarith only [contra,comp]

theorem Models.obstruction (m : Models F d f) (l : Large F d)
    (sep : ∀ᶠ i in along F, Sparse i.S (rad i.R 1) i.H) : ¬ Effective (balance dim f) 2 (1/dim) := by
  rintro ⟨x,y,t,hx,hy,ht,_,_,_,h,eff⟩
  exact m.obstruct l hx hy ht h eff (l.tested sep hx hy ht h)

theorem no_large (hd : ((dim:ℝ)+2)/2 < d) (l : Large F d)
    (sep : ∀ᶠ i in along F, Sparse i.S (rad i.R 1) i.H) : False := by
  obtain ⟨f,m⟩ := l.models
  have pos : 0 < (dim:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne dim))
  apply m.obstruction l sep
  apply regularize (m.branch l) (d := (d+(dim-1:ℝ))/dim) ((lt_div_iff₀ pos).mpr (by linarith))
  · intro x y hx hy edge
    unfold face balance; rw [edge]
    exact div_le_div_of_nonneg_right (by simpa [face,edge] using m.edge l sep x y hx hy edge) pos.le
  · intro g hg α ha growth
    apply effective hg (α := α) (β := α) (by linarith) _ (by norm_num) (by positivity)
    intro x y hx hy hxy; rw [← mul_add]; exact growth x y hx hy hxy

theorem no_sparse_all (hd : ((dim:ℝ)+2)/2 < d) (w : WideSparse dim d) : False := by
  obtain ⟨F,l,sep⟩ := w.large (by linarith [Nat.cast_nonneg (α := ℝ) dim])
  exact no_large hd l sep

theorem hyperplane_all : Simplex.HyperplaneExponent (dim+1) := by
  by_contra bad
  obtain ⟨d,hd,w⟩ := orient (Nat.pos_of_ne_zero (NeZero.ne dim)) bad
  exact no_sparse_all hd (w.sparse (by linarith [Nat.cast_nonneg (α := ℝ) dim]))

#print axioms hyperplane_all
#print axioms Models.obstruction
#print axioms no_large
end
end ObjectiveTransport.Triple.CPZProof
