import Pure.UniversalPrior.MuRandom

/-! Lower rational offers are closed under products and input-dependent
powers. For reciprocals the input is an upper cut encoded by its complement. -/
namespace UniversalPrior
open Primrec Filter
open scoped Topology
variable {X : Type} [Primcodable X] {f g : X → ℝ}

private theorem cofinal {q : ℝ} {a : ℕ → ℕ × ℕ} (hle : ∀ n, val (a n) ≤ q)
    (hgt : ∀ r, r < q → ∃ n, r < val (a n)) :
    ∃ i : ℕ → ℕ, Tendsto (fun k => val (a (i k))) atTop (𝓝 q) := by
  choose i hi using fun k : ℕ => hgt (q - 1/(k+1:ℝ)) (sub_lt_self _ (by positivity))
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub q
  rw [sub_zero] at h
  exact ⟨i,tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun k => (hi k).le) (fun _ => hle _)⟩

theorem Lower.mul (h : Lower f) (k : Lower g) : Lower (fun x => f x * g x) := by
  obtain ⟨a,ha,al,ag⟩ := h
  obtain ⟨b,hb,bl,bg⟩ := k
  refine ⟨_,prim_qmul.comp (ha.comp (fst.pair (fst.comp (unpair.comp snd))))
    (hb.comp (fst.pair (snd.comp (unpair.comp snd)))),fun x n => ?_,fun x q hq => ?_⟩
  · rw [val_qmul]; exact mul_le_mul (al _ _) (bl _ _) (val_nonneg _) ((val_nonneg _).trans (al x 0))
  obtain ⟨i,hi⟩ := cofinal (al x) (ag x)
  obtain ⟨j,hj⟩ := cofinal (bl x) (bg x)
  obtain ⟨l,hl⟩ := ((hi.mul hj).eventually_const_lt hq).exists
  exact ⟨Nat.pair (i l) (j l),by simpa only [Nat.unpair_pair,val_qmul] using hl⟩

theorem Lower.pow (h : Lower f) {n : X → ℕ} (hn : Primrec n) : Lower (fun x => (f x)^(n x)) := by
  obtain ⟨a,ha,al,ag⟩ := h
  let q (z : X × ℕ) := ((a z).1 ^ n z.1,((a z).2+1) ^ n z.1 - 1)
  have hw := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hq : Primrec q := (hw.comp (fst.comp ha) (hn.comp fst)).pair
    (nat_sub.comp (hw.comp (succ.comp (snd.comp ha)) (hn.comp fst)) (const 1))
  have eq (z) : val (q z) = val (a z) ^ (n z.1) := by
    simp [q,val,Nat.cast_sub (Nat.one_le_pow (n z.1) _ (Nat.succ_pos (a z).2)),div_pow]
  refine ⟨q,hq,fun x m => ?_,fun x r hr => ?_⟩
  · rw [eq]; exact pow_le_pow_left₀ (val_nonneg _) (al x m) _
  obtain ⟨i,hi⟩ := cofinal (al x) (ag x)
  obtain ⟨k,hk⟩ := ((hi.pow (n x)).eventually_const_lt hr).exists
  exact ⟨i k,by rw [eq]; exact hk⟩

theorem Lower.inv (h : Lower (fun x => 1-f x)) (hp : ∀ x, 0 < f x) : Lower (fun x => (f x)⁻¹) := by
  obtain ⟨a,ha,al,ag⟩ := h
  let q (z : X × ℕ) := ((a z).2 + 1,(a z).2 - (a z).1)
  have hq : Primrec q := (succ.comp (snd.comp ha)).pair (nat_sub.comp (snd.comp ha) (fst.comp ha))
  have eq (z) : val (q z) = (1-val (a z))⁻¹ := by
    have hl : val (a z) < 1 := (al z.1 z.2).trans_lt (sub_lt_self _ (hp z.1))
    rw [val,div_lt_iff₀ (by positivity),one_mul] at hl
    have hle : (a z).1 ≤ (a z).2 := Nat.le_of_lt_succ (by exact_mod_cast hl)
    simp only [q,val,Nat.cast_sub hle,Nat.cast_succ]; rw [one_sub_div (by positivity),inv_div]
    congr 1; ring
  refine ⟨q,hq,fun x n => ?_,fun x r hr => ?_⟩
  · dsimp only; rw [eq,← one_div,← one_div (f x)]; exact one_div_le_one_div_of_le (hp x) (by linarith [al x n])
  obtain ⟨i,hi⟩ := cofinal (al x) (ag x)
  have ht := hi.const_sub 1
  rw [sub_sub_cancel] at ht
  obtain ⟨k,hk⟩ := ((ht.inv₀ (hp x).ne').eventually_const_lt hr).exists
  exact ⟨i k,by rw [eq]; exact hk⟩

open scoped Classical in
theorem Lower.branch {X : Type} [Primcodable X] {f g : X → ℝ} {p : X → Prop}
    (h : PrimrecPred p) (hf : Lower f) (hg : Lower g) : Lower (fun z => if p z then f z else g z) := by
  obtain ⟨a,ha,al,ag⟩ := hf
  obtain ⟨b,hb,bl,bg⟩ := hg
  refine ⟨_,Primrec.ite (h.comp fst) ha hb,fun x n => ?_,fun x r hr => ?_⟩
  · by_cases e : p x <;> simp only [e,if_true,if_false] <;> first | apply al | apply bl
  · by_cases e : p x <;> simp only [e,if_true,if_false] at hr ⊢ <;> first | exact ag x r hr | exact bg x r hr

end UniversalPrior
