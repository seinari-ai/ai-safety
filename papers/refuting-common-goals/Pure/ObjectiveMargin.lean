import Pure.ObjectiveCoupling

/-! For correlated binary objectives, uniform positive margin restores
a finite witness bound. Rows may allow arbitrary sets of pairs. The same
bound applies to live bands by quantifying over all live values as well. -/
namespace ObjectiveTransport.Margin
open Finset
noncomputable section
variable {X : Type} {n : ℕ}

def pred (z : ℝ × ℝ) (t : ℝ) := t * z.1 + (1-t) * z.2

def square := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1

def center (i : Fin n) : ℝ := (2*(i.val:ℝ)+1)/(2*n)

theorem center_mem (i : Fin n) : center i ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_le _ |>.trans_lt i.isLt
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  unfold center; exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem net (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin n, |t-center i| ≤ 1/(2*n) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have lo : 0 ≤ (n:ℝ)*t := mul_nonneg pos.le ht.1
  have choose : ∃ i : Fin n, (i.val:ℝ) ≤ n*t ∧ n*t ≤ (i.val:ℝ)+1 := by
    rcases ht.2.eq_or_lt with rfl|lt
    · refine ⟨⟨n-1,by omega⟩,?_⟩
      simp only [mul_one,Nat.cast_sub hn,Nat.cast_one]; constructor <;> linarith
    · exact ⟨⟨⌊(n:ℝ)*t⌋₊,(Nat.floor_lt lo).mpr (by nlinarith)⟩,Nat.floor_le lo,
        (Nat.lt_floor_add_one _).le⟩
  obtain ⟨i,h,k⟩ := choose
  refine ⟨i,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩ <;> unfold center <;> field_simp <;> linarith

theorem lipschitz (z : ℝ × ℝ) (s t y : ℝ) :
    |pred z s-y| - |pred z t-y| ≤ |s-t| * |z.1-z.2| := by
  apply (abs_sub_abs_le_abs_sub _ _).trans
  rw [← abs_mul,show pred z s-y-(pred z t-y) = (s-t)*(z.1-z.2) from by unfold pred; ring]

/-- N selected rows preserve the margin up to L/(2N) for slope cap L. -/
theorem compress (S : X → Set (ℝ × ℝ)) (Y : X → Set ℝ) {L : ℝ}
    (cap : ∀ x, ∀ z ∈ S x, |z.1-z.2| ≤ L)
    {ε : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x, ∀ z ∈ S x, ∀ y ∈ Y x, ε ≤ |pred z t-y|)
    (hn : 0 < n) : ∃ I : Finset X, I.card ≤ n ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ x ∈ I, ∀ z ∈ S x, ∀ y ∈ Y x, ε-L/(2*n) ≤ |pred z t-y| := by
  classical
  choose f hf using fun i : Fin n => h (center i) (center_mem i)
  refine ⟨univ.image f,card_image_le.trans (by simp),fun t ht => ?_⟩
  obtain ⟨i,hi⟩ := net hn ht
  refine ⟨f i,mem_image_of_mem _ (mem_univ _),fun z hz y hy => ?_⟩
  have l := lipschitz z (center i) t y
  rw [abs_sub_comm (center i)] at l
  have bound := l.trans (mul_le_mul hi (cap _ _ hz) (abs_nonneg _) (by positivity))
  rw [one_div,inv_mul_eq_div] at bound
  linarith [hf i z hz y hy]

theorem capped (S : X → Set (ℝ × ℝ)) (Y : X → Set ℝ) {L : ℝ}
    (cap : ∀ x, ∀ z ∈ S x, |z.1-z.2| ≤ L)
    {ε η : ℝ} (gap : η < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x, ∀ z ∈ S x, ∀ y ∈ Y x, ε ≤ |pred z t-y|) :
    ∃ I : Finset X, I.card ≤ ⌊L/(2*(ε-η))⌋₊+1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ x ∈ I, ∀ z ∈ S x, ∀ y ∈ Y x, η < |pred z t-y| := by
  let N := ⌊L/(2*(ε-η))⌋₊+1
  have pos : 0 < (N:ℝ) := by unfold N; positivity
  have hN : L/(2*(ε-η)) < N := by unfold N; rw [Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  have dep : 0 < ε-η := sub_pos.mpr gap
  have sm : L/(2*N) < ε-η := by
    rw [div_lt_iff₀ (by positivity)] at hN ⊢
    linarith
  obtain ⟨I,b,f⟩ := compress S Y cap h (show 0 < N from Nat.succ_pos _)
  refine ⟨I,b,fun t ht => ?_⟩
  obtain ⟨x,hx,hf⟩ := f t ht
  exact ⟨x,hx,fun z hz y hy => lt_of_lt_of_le (by linarith) (hf z hz y hy)⟩

theorem sparse (S : X → Set (ℝ × ℝ)) (Y : X → Set ℝ) (hS : ∀ x, S x ⊆ square)
    {ε η : ℝ} (gap : η < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x, ∀ z ∈ S x, ∀ y ∈ Y x, ε ≤ |pred z t-y|) :
    ∃ I : Finset X, I.card ≤ ⌊1/(2*(ε-η))⌋₊+1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ x ∈ I, ∀ z ∈ S x, ∀ y ∈ Y x, η < |pred z t-y| := by
  refine capped S Y ?_ gap h
  intro i z hz
  obtain ⟨⟨a,b⟩,c,d⟩ := hS i hz
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

/-- Place the lower-bound nodes on both endpoints, with spacing twice
that of a nearest-node radius. -/
def node (i : Fin (n+1)) : ℝ := i.val/(n:ℝ)

theorem node_mem (i : Fin (n+1)) : node i ∈ Set.Icc (0:ℝ) 1 := by
  by_cases eq : n = 0
  · simp [node,eq]
  have pos : 0 < (n:ℝ) := by positivity
  have h : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨by unfold node; positivity,(div_le_iff₀ pos).mpr (by linarith)⟩

theorem nearest (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin (n+1), |t-node i| ≤ 1/(2*n) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  let r := n*t+1/2
  have lo : 0 ≤ r := by have := ht.1; unfold r; positivity
  have lt : ⌊r⌋₊ < n+1 := (Nat.floor_lt lo).mpr (by push_cast; unfold r; nlinarith [ht.2])
  have a := Nat.floor_le lo; have b := Nat.lt_floor_add_one r
  refine ⟨⟨_,lt⟩,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩ <;> simp only [node] <;> field_simp <;>
    dsimp only [r] at a b <;> linarith

theorem spaced (hn : 0 < n) {i j : Fin (n+1)} (ne : i ≠ j) : 1/(n:ℝ) ≤ |node i-node j| := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_abs]; rcases lt_or_gt_of_ne ne with h|h
  · right; have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold node; field_simp; linarith
  · left; have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    unfold node; field_simp; linarith

#print axioms compress
#print axioms capped
#print axioms sparse
end
end ObjectiveTransport.Margin
