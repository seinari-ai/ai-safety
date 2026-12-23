import WhiteBox.Frontier
import WhiteBox.Examples

/-! A projective packing test. Normalizing by a signed largest entry saves
one dimension, and costs the index of the chosen face. -/
namespace WhiteBox.Robust
noncomputable section
variable {B D C : Type} [Fintype B] [Fintype D] {s n : ℕ} {η ρ δ : ℝ}
  {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

theorem projective (H : Shell obs bad s ρ) (hn : 2 ≤ Fintype.card B)
    (hd : 0 < δ) (he : δ*ρ ≤ η) (hc : Can obs bad 1 0 (n+1) η) :
    Fintype.card B ≤ (n+1) * ⌈2/δ⌉₊^n := by
  classical
  obtain ⟨m,hm⟩ := separated H hd he hc
  let a := fun (x : B) (j : Fin (n+1)) => (m 0 j).val x
  have sep (x y : B) (h : x ≠ y) (k : ℝ) (hk : |k| ≤ 1) :
      ¬ ∀ j, |a x j - k*a y j| ≤ δ := by
    intro hz
    exact hm Finset.univ (by simp) x y h k hk (fun i _ => by rw [Subsingleton.elim i 0]; exact hz)
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp hn
  have peak (x : B) : ∃ i, 0 < |a x i| ∧ ∀ j, |a x j| ≤ |a x i| := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |a x j|) Finset.univ_nonempty
    refine ⟨i,?_,fun j => hi j (Finset.mem_univ _)⟩
    by_contra! h
    obtain ⟨y,hy⟩ := exists_ne x
    apply sep x y hy.symm 0 (by norm_num)
    intro j
    rw [zero_mul,sub_zero]
    exact (hi j (Finset.mem_univ _)).trans (h.trans hd.le)
  choose i hp hm' using peak
  let r := fun x => a x (i x)
  have pos (x) : 0 < |r x| := hp x
  have nz (x) : r x ≠ 0 := abs_pos.mp (pos x)
  have le (x) : |r x| ≤ 1 := (m 0 (i x)).property x
  let z := fun x j => a x j / r x
  have hz (x j) : |z x j| ≤ 1 := by
    rw [show z x j = _ from rfl,abs_div,div_le_iff₀ (pos x),one_mul]
    exact hm' x j
  obtain ⟨c,box⟩ := bins hd
  let code (x : B) : Fin (n+1) × (Fin n → Fin ⌈2/δ⌉₊) :=
    (i x,fun j => c (z x ((i x).succAbove j)))
  have imp (x y) (e : code x = code y) (hr : |r x| ≤ |r y|) : x = y := by
    by_contra h
    have ei : i x = i y := congrArg Prod.fst e
    apply sep x y h (r x/r y) (by rw [abs_div,div_le_iff₀ (pos y),one_mul]; exact hr)
    intro j
    have hclose : |z x j - z y j| ≤ δ := by
      by_cases hj : j = i x
      · have hx : z x j = 1 := by rw [hj]; exact div_self (nz x)
        have hy : z y j = 1 := by rw [hj,ei]; exact div_self (nz y)
        simpa [hx,hy] using hd.le
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      apply box _ _ (hz ..) (hz ..)
      have heq : c (z x ((i x).succAbove k)) = c (z y ((i y).succAbove k)) :=
        congrFun (congrArg Prod.snd e) k
      rwa [← ei] at heq
    have eq : a x j - r x/r y*a y j = r x * (z x j - z y j) := by
      unfold z
      rw [mul_sub,mul_div_cancel₀ _ (nz x)]
      ring
    rw [eq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (le x)).trans hclose
  have hi : Function.Injective code := by
    intro x y e
    rcases le_total |r x| |r y| with h|h
    · exact imp x y e h
    · exact (imp y x e.symm h).symm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi

end
end WhiteBox.Robust
