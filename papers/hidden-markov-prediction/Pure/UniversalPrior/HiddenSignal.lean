import Pure.UniversalPrior.Hidden
import Pure.UniversalPrior.LowerCut

/-! Encode a c.e. event by a rational-valued probability. A witness at
its first stage t gives mass 1/(t+4). Absence gives zero. Both the mass
and its residual share of a half have uniform lower names. -/
namespace UniversalPrior.Hidden
open Primrec
open scoped Classical
variable {X : Type} [Primcodable X]

def Quoted (r : ℝ) := ∃ q, r = val q

theorem Quoted.add {a b : ℝ} (ha : Quoted a) (hb : Quoted b) : Quoted (a+b) := by
  obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb
  exact ⟨qadd x y,(val_qadd _ _).symm⟩

theorem signal {P : X → Prop} (he : REPred P) :
    ∃ f : X → ℝ, Lower f ∧ Lower (fun x => 1/2 - f x) ∧
      ∀ x, (0 < f x ↔ P x) ∧ f x ≤ 1/4 ∧ Quoted (f x) ∧ Quoted (1/2 - f x) := by
  obtain ⟨b,hb,eb⟩ := re_iff_prim_witness.mp he
  let ok (n : ℕ) (x : X) := b (x,n) = true
  let q (n : ℕ) := 1/((n:ℝ)+4)
  let f (x : X) := if h : ∃ n, ok n x then q (Nat.find h) else 0
  let yes (n : ℕ) := ((1,n+3) : ℕ × ℕ)
  let rem (n : ℕ) := ((n+2,2*n+7) : ℕ × ℕ)
  have yv (n) : val (yes n) = q n := by simp [val,yes,q]; ring
  have rv (n) : val (rem n) = 1/2 - q n := by
    simp [val,rem,q]; field_simp; ring
  have zp : val (0,0) = 0 := by simp [val]
  have qp (n) : 0 < q n := by unfold q; positivity
  have qm : Antitone q := fun i j ij => one_div_le_one_div_of_le (by positivity) (by gcongr)
  have bound (x) : 0 ≤ f x ∧ f x ≤ 1/4 := by
    unfold f; split
    · exact ⟨(qp _).le,(qm (Nat.zero_le _)).trans (by simp [q])⟩
    · norm_num
  have ht : PrimrecRel ok := Primrec.eq.comp (hb.comp (snd.pair fst)) (const true)
  have hp : PrimrecRel (fun n x => ∀ i ∈ List.range n, ¬ ok i x) :=
    ht.not.forall_mem_list.comp (list_range.comp fst) snd
  refine ⟨f,?_,?_,fun x => ?_⟩
  · refine ⟨_,Primrec.ite ht.swap ((const 1).pair (nat_add.comp snd (const 3))) (const (0,0)),
      fun x n => ?_,fun x r hr => ?_⟩
    · change val (if ok n x then yes n else (0,0)) ≤ f x
      split
      · rename_i h; rw [yv]; unfold f; rw [dif_pos (show ∃ t, ok t x from ⟨n,h⟩)]
        exact qm (Nat.find_min' _ h)
      · rw [zp]; exact (bound x).1
    · change ∃ n, r < val (if ok n x then yes n else (0,0))
      unfold f at hr; split at hr
      · rename_i h; exact ⟨_,by rw [if_pos (Nat.find_spec h),yv]; exact hr⟩
      · exact ⟨0,by split <;> [exact hr.trans_le (val_nonneg _); rwa [zp]]⟩
  · refine ⟨_,Primrec.ite hp.swap ((nat_add.comp snd (const 2)).pair
      (nat_add.comp (nat_mul.comp (const 2) snd) (const 7))) (const (0,0)),fun x n => ?_,fun x r hr => ?_⟩
    · change val (if ∀ i ∈ List.range n, ¬ ok i x then rem n else (0,0)) ≤ _
      split
      · rename_i h; rw [rv]; apply sub_le_sub_left
        unfold f; split
        · rename_i e; exact qm (le_of_not_gt fun lt => h _ (List.mem_range.mpr lt) (Nat.find_spec e))
        · exact (qp _).le
      · rw [zp]; linarith [(bound x).2]
    · change ∃ n, r < val (if ∀ i ∈ List.range n, ¬ ok i x then rem n else (0,0))
      dsimp only [f] at hr; split at hr
      · rename_i h; refine ⟨Nat.find h,?_⟩
        rw [if_pos (fun i hi => Nat.find_min h (List.mem_range.mp hi)),rv]; exact hr
      · rename_i h
        obtain ⟨n,hn⟩ := exists_nat_gt (1/(1/2-r))
        have lt : q n < 1/2-r := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+4)).mpr (by
          linarith [(div_lt_iff₀ (by linarith : 0 < 1/2-r)).mp hn])
        refine ⟨n,?_⟩; rw [if_pos (fun i _ hi => h ⟨i,hi⟩),rv]; linarith
  · refine ⟨?_,(bound x).2,?_⟩
    · rw [eb]; change 0 < f x ↔ ∃ n, ok n x
      unfold f; split <;> rename_i h
      · exact iff_of_true (qp _) h
      · exact iff_of_false (lt_irrefl _) h
    · unfold f; split
      · exact ⟨⟨_,(yv _).symm⟩,⟨_,(rv _).symm⟩⟩
      · exact ⟨⟨_,zp.symm⟩,⟨(1,1),by norm_num [val]⟩⟩

#print axioms signal
end UniversalPrior.Hidden
