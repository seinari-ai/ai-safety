import Pure.UniversalPrior.Theorem

/-!
# The witness can be taken left-c.e.

A search whose closed cylinders are permanently discarded enumerates the
lower cut of its surviving branch. The statement uses the usual binary
real (supremum of its dyadic truncations) and recursively enumerable strict
signed rational cuts, with no computability hypothesis on the branch itself.
-/
namespace UniversalPrior

def numeral (x : Word) : ℕ := x.foldl (fun n b => n * 2 + b.toNat) 0
noncomputable def binaryReal (α : ℕ → Bool) : ℝ :=
  sSup (Set.range fun n => (numeral (pref α n) : ℝ) / (2:ℝ)^n)
def LeftCE (α : ℕ → Bool) : Prop := LowerCut (fun _ : ℕ => binaryReal α)

namespace Truncation
open Primrec

theorem prim_numeral : Primrec numeral := by
  exact Primrec.list_foldl (h := fun (_ : Word) (z : ℕ × Bool) => z.1 * 2 + z.2.toNat)
    .id (.const 0) (nat_add.comp (nat_mul.comp (fst.comp snd) (.const 2))
      ((dom_bool Bool.toNat).comp (snd.comp snd)))

theorem digit (x : Word) (b : Bool) : numeral (x ++ [b]) = numeral x * 2 + b.toNat := by
  simp [numeral]

theorem block (x : Word) {k a : ℕ} (ha : a < 2^k) :
    numeral (kid k x a) = numeral x * 2^k + a := by
  induction k generalizing a with
  | zero => simp [kid,show a = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at ha
    have h := ih (a := a/2) (by omega)
    rw [kid,bits_succ,← List.append_assoc,digit,← show kid k x (a/2) = x ++ bits k (a/2) from rfl,h,pow_succ,← mul_assoc]
    by_cases he : a%2 = 1 <;> simp [he] <;> omega

theorem trunc_lub (α : ℕ → Bool) :
    IsLUB (Set.range fun n => (numeral (pref α n) : ℝ) / (2:ℝ)^n) (binaryReal α) := by
  refine isLUB_csSup (Set.range_nonempty _) ?_
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨a,ha,he⟩ := bits_surj (pref α n)
  rw [show (pref α n).length = n by simp [pref]] at he ha
  have h := block [] ha
  simp only [kid,List.nil_append,he] at h
  have hn : numeral (pref α n) = a := by simpa [numeral] using h
  dsimp only
  rw [hn,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast ha.le

theorem trunc_mono (α : ℕ → Bool) : Monotone (fun n => (numeral (pref α n) : ℝ) / (2:ℝ)^n) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [pref_succ,digit,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp; linarith [(Nat.cast_nonneg (α n).toNat : (0:ℝ) ≤ _)]

variable {A : Offer} {f : ℕ → Cmd} {k : ℕ} {α : ℕ → Bool}

theorem true_next (α : ℕ → Bool) (n k : ℕ) :
    ∃ a < 2^k, pref α ((n+1)*k) = kid k (pref α (n*k)) a := by
  let tail := List.ofFn fun i : Fin k => α (n*k+i.val)
  obtain ⟨a,ha,he⟩ := bits_surj tail
  rw [show tail.length = k by simp [tail]] at ha he
  refine ⟨a,ha,?_⟩
  rw [kid,he,Nat.succ_mul]; unfold pref; rw [List.ofFn_add]; rfl

/-- A later sibling of a permanent child is never entered. Compare the
base-2 numerals at equal depths, retaining equality of the words at ties. -/
theorem entered (hk : 0 < k) (hα : ∀ n, Live A k f (pref α (n*k))) (s n : ℕ)
    (w : Word) (hw : w ∈ (run A k f s).1) (hl : w.length = n*k) :
    numeral w < numeral (pref α (n*k)) ∨ w = pref α (n*k) := by
  have tr := tree_run hk A f s
  induction n generalizing w with
  | zero => right; simp_all [pref]
  | succ n ih =>
    rw [Nat.succ_mul] at hl
    let x := w.take (n*k)
    let y := w.drop (n*k)
    have hx : x.length = n*k := by simp [x,hl]
    have hy : y.length = k := by simp [y,hl]
    have hxo := tr.up _ hw x (by rw [hx]; exact dvd_mul_left k n) (List.take_prefix ..)
    obtain ⟨b,hb,he⟩ := bits_surj y
    rw [hy] at hb he
    have hw' : w = kid k x b := by rw [kid,he]; exact (List.take_append_drop _ _).symm
    obtain ⟨a,ha,heq⟩ := true_next α n k
    rw [hw',heq,block x hb,block _ ha]
    rcases ih _ hxo hx with hlt|he
    · left
      have h := Nat.mul_le_mul_right (2^k) (Nat.succ_le_iff.mpr hlt)
      rw [Nat.succ_mul] at h; omega
    · have hba : b ≤ a := by
        by_contra! hgt
        have hp := tr.prev x b hb (hw' ▸ hw) a hgt
        apply (hα (n+1)).openAt s
        rwa [heq,← he]
      rcases lt_or_eq_of_le hba with hlt|he'
      · left; rw [he]; omega
      · right; rw [he,he']

private def dyadic (w : Word) : ℕ × ℕ := (numeral w, 2^w.length - 1)
private theorem val_dyadic (w : Word) : val (dyadic w) = (numeral w : ℝ) / 2^w.length := by
  simp [val,dyadic,Nat.cast_sub (Nat.two_pow_pos w.length)]

theorem left_ce (hk : 0 < k) (hA : Primrec A) (hf : Primrec f)
    (hα : ∀ n, Live A k f (pref α (n*k))) : LeftCE α := by
  let words := fun n => (run A k f n).1
  let get := fun i : ℕ => (words i.unpair.1).getD i.unpair.2 []
  have hwords : Primrec words := fst.comp ((prim_run hA hf).comp (.const k) .id)
  have hget : Primrec get := (list_getD []).comp (hwords.comp (fst.comp unpair)) (snd.comp unpair)
  have hdy : Primrec dyadic := prim_numeral.pair (nat_sub.comp (prim_pow2.comp list_length) (.const 1))
  have hmem (i : ℕ) : get i ∈ words i.unpair.1 := by
    unfold get
    rw [List.getD_eq_getElem?_getD]
    by_cases hb : i.unpair.2 < (words i.unpair.1).length
    · rw [List.getElem?_eq_getElem hb]; exact List.getElem_mem _
    · rw [List.getElem?_eq_none (by omega : (words i.unpair.1).length ≤ i.unpair.2)]
      exact (tree_run hk A f _).root
  apply Lower.cut
  refine ⟨fun z => dyadic (get z.2), hdy.comp (hget.comp snd), ?_, ?_⟩
  · intro _ i
    have ht := tree_run hk A f i.unpair.1
    obtain ⟨n,hn⟩ := ht.aligned _ (hmem i)
    rw [mul_comm] at hn
    have hle := entered hk hα i.unpair.1 n _ (hmem i) hn
    have hu : numeral (get i) ≤ numeral (pref α (n*k)) := hle.elim le_of_lt (fun he => he ▸ le_rfl)
    rw [val_dyadic,hn]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity : (0:ℝ) ≤ 2^(n*k))).trans
      ((trunc_lub α).1 ⟨n*k,rfl⟩)
  · intro _ q hq
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (lt_isLUB_iff (trunc_lub α)).mp hq
    obtain ⟨s,hs⟩ := (hα n).1
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hs
    have hg : get (Nat.pair s j) = pref α (n*k) := by
      simp only [get,Nat.unpair_pair,List.getD_eq_getElem?_getD,words,List.getElem?_eq_getElem hj]
      exact he
    refine ⟨Nat.pair s j,?_⟩
    dsimp only
    rw [hg,val_dyadic,show (pref α (n*k)).length = n*k by simp [pref]]
    exact hn.trans_le (trunc_mono α (Nat.le_mul_of_pos_right n hk))

end Truncation

open Filter
open scoped Topology Classical

/-- Keep the primitive recursive scheduler and the permanent prefixes when
passing to the binary witness; these give the additional lower cut. -/
theorem nonconvergence_leftCE {M : Word → ℝ} (hm : Semimeasure M) (hl : LowerCut M)
    (hd : ∀ S, Semimeasure S → LowerCut S → ∃ c : ℝ, 0 < c ∧ ∀ x, c * S x ≤ M x) :
    ∃ α, LeftCE α ∧ Random α ∧ (∃ ε : ℝ, 0 < ε ∧ ∃ B K : ℕ, ∀ n,
      n ≤ B * (((Finset.range n).filter (MassErrorAt M α ε)).card + K)) ∧
      ¬ Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ ¬ Tendsto (normalized M α) atTop (𝓝 (1/2)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c < (1 / (2:ℝ)^n) / M (pref α n)) := by
  apply mass_transfer_with (P := LeftCE) hm (hl.lower hm.nonneg) (fun S hs he => hd S hs he.cut)
  intro r hr hlr hdr
  obtain ⟨A,hA,hb,ha⟩ := hlr
  obtain ⟨f,hf,hfair⟩ := fair_schedule Cmd
  let D := fun i n : ℕ => (run A (2*i+3) f n).2.2
  have hpr : Primrec₂ D := by
    open Primrec in
      exact snd.comp (snd.comp ((prim_run hA hf).comp
        (nat_add.comp (nat_mul.comp (const 2) fst) (const 3)) snd))
  have hmono (i : ℕ) (x : Word) : Monotone (fun n => paid (D i n) x) :=
    fun _ _ h => (growth (k := 2*i+3) (by omega) A f h).amt x
  have hq (i n : ℕ) : paid (D i n) [] ≤ 5/(2:ℝ)^(2*i+3) := by
    have tr := tree_run (k := 2*i+3) (by omega) A f n
    exact tr.cap _ tr.root tr.clean
  obtain ⟨p,hp,hn,hadd,hroot,hlub⟩ := paid_limit D hpr hmono hq
  obtain ⟨i,hi⟩ := spike hdr p hp hn hadd hroot
  have hs : Search A (2*i+3) f r (p i) := by
    refine ⟨by omega,?_,hfair,hr,hb,ha,hlub i,hi⟩
    exact le_trans (by norm_num : (5:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨α,hα⟩ := branch _ hs.pos (Live A (2*i+3) f) hs.rootLive (fun _ => hs.live_child)
  exact ⟨α,Truncation.left_ce hs.pos hA hf hα,hs.witness_on hdr hα⟩

#print axioms nonconvergence_leftCE
end UniversalPrior
