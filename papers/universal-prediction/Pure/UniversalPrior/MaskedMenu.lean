import Pure.UniversalPrior.MaskedGuard
import Pure.UniversalPrior.SchnorrMenu

/-! Guarded clopen comparison. The stake is the guaranteed reserve for a
chunk, not necessarily its current row's exact cell probability. A decidable
support test rules out zero cylinders before the interval race. -/
namespace UniversalPrior.Masked
open Weak MeasureTheory Primrec Atomless
open scoped Classical

theorem prim_depth (W : System) : Primrec (fun z : ℕ × Round × ℕ => depth W z.1 z.2.1 z.2.2) := by
  have h : Primrec₂ (fun z : ℕ × Round => level W z.1 z.2) := by
    let f (_z : ℕ × Round) (p : ℕ × ℕ) := W.base * (W.base * (p.2 + (span _z.1+W.gap)) + 5)
    have hf : Primrec₂ f := nat_mul.comp (const W.base) (nat_add.comp
      (nat_mul.comp (const W.base) (nat_add.comp (snd.comp snd) (nat_add.comp (prim_span.comp (fst.comp fst)) (const W.gap)))) (const 5))
    refine (nat_rec (list_length.comp (fst.comp snd)) hf).of_eq ?_
    intro z n
    induction n with
    | zero => rfl
    | succ n ih => simp only [level,ih,f]
  exact h.comp (fst.pair (fst.comp snd)) (succ.comp (snd.comp snd))

theorem prim_prec (W : System) : Primrec (fun z : ℕ × Round × ℕ => prec W z.1 z.2.1 z.2.2) :=
  prim_pow2.comp (nat_add.comp (nat_mul.comp (const W.base)
    (nat_add.comp (prim_depth W) (nat_add.comp (prim_span.comp fst) (const W.gap)))) (const 5))

private def gate (w : System) (x : Word) (P : Prop) := live w x ∧ P
private theorem prim_gate (w : System) : PrimrecPred (fun z : Word × Bool => gate w z.1 (z.2 = true)) :=
  ((w.row_eff.and w.support).comp fst).and (Primrec.eq.comp snd (const true))

private def chunk (z : Input) := z.2.2.2.2.2
private theorem prim_chunk : Primrec chunk := snd.comp (snd.comp (snd.comp (snd.comp snd)))

private def lost (w : System) (z : Input) := Weak.cyl (chunk z) \ region w.cell (gate w) z

private theorem names (w : System) : Lower (fun z => mass w (lost w z)) ∧
    Lower (fun z => 1 - mass w (lost w z)) ∧ ∀ z, MeasurableSet (lost w z) := by
  let P (z : Input) (y : Word) := chunk z <+: y ∧ ¬ good w.cell (gate w) y z
  have hp : PrimrecRel P := (prim_prefix.comp (prim_chunk.comp fst) snd).and
    (prim_good _ _ w.cell_eff (prim_gate w)).swap.not
  have eq (z : Input) (y : Word) (len : y.length = resolution z) (α : Weak.Path) (hy : α ∈ Weak.cyl y) :
      P z y ↔ α ∈ lost w z := by
    exact and_congr ⟨fun h => sub_cyl h hy,fun h => common_cyl_prefix h hy
      ((resolution_chunk z).trans_eq len.symm)⟩ (not_congr (good_iff _ _ w.len z len hy))
  have name (A : Input → Word → Prop) (S : Input → Set Weak.Path) (ha : PrimrecRel A)
      (he : ∀ z y, y.length = resolution z → ∀ α ∈ Weak.cyl y, A z y ↔ α ∈ S z) :
      Lower (fun z => mass w (S z)) ∧ ∀ z, MeasurableSet (S z) := by
    let B (z : Input) (y : Word) := y.length = resolution z ∧ A z y
    have h : S = fun z => opens (B z) := by
      ext z α
      constructor
      · intro hz
        have len : (pref α (resolution z)).length = resolution z := List.length_ofFn
        have hy : α ∈ Weak.cyl (pref α (resolution z)) := by simp [Weak.cyl,pref]
        exact ⟨_,⟨len,(he _ _ len α hy).mpr hz⟩,hy⟩
      · rintro ⟨y,⟨len,ha⟩,hy⟩; exact (he _ y len α hy).mp ha
    rw [h]
    exact ⟨CylinderLaw.lower_opens (ν := w.ν) w.cylinder w.src.lower (A := B) (re_prim ((Primrec.eq.comp (list_length.comp snd)
      (prim_resolution.comp fst)).and ha)),fun z => (opens_open (B z)).measurableSet⟩
  obtain ⟨hl,hm⟩ := name P (lost w) hp eq
  have hc := (name (fun z y => ¬ P z y) (fun z => (lost w z)ᶜ) hp.not
    (fun z y l α hy => not_congr (eq z y l α hy))).1
  refine ⟨hl,?_,hm⟩
  convert hc using 1
  funext z
  rw [mass,mass,measureReal_compl (hm z)]; simp [Measure.real]

private def stake (w : System) (z : Input) := w.slack z.1 * w.μ (chunk z)

private theorem stake_names (w : System) : Lower (stake w) ∧ Lower (fun z => 1 - stake w z) := by
  have hs : Lower (fun z : Input => w.slack z.1) := w.slack_low.pull fst
  have hu : Lower (fun z : Input => 1-w.slack z.1) := w.slack_up.pull fst
  refine ⟨hs.mul (w.src.lower.pull prim_chunk),?_⟩
  convert hu.add (hs.mul (w.src.upper.pull prim_chunk)) using 1
  funext z; unfold stake; ring

private theorem fit_iff (w : System) (z : Input) {d : ℝ} (hd : 0 < d) :
    fit w z d ↔ 0 < w.μ (chunk z) ∧ d * mass w (lost w z) ≤ stake w z := by
  have e : region w.cell (gate w) z = Weak.cyl (chunk z) \ lost w z := by
    unfold lost; exact (Set.sdiff_sdiff_cancel_left Set.inter_subset_right).symm
  have sub : lost w z ⊆ Weak.cyl (chunk z) := Set.sdiff_subset
  refine and_congr_right fun _ => ?_
  change (1-w.slack z.1/d) * mass w (Weak.cyl (chunk z)) ≤ mass w (region w.cell (gate w) z) ↔ _
  rw [e, show mass w (Weak.cyl (chunk z) \ lost w z) = mass w (Weak.cyl (chunk z)) - mass w (lost w z)
      from measureReal_sdiff sub ((names w).2.2 z),show mass w (Weak.cyl (chunk z)) = _ from w.cylinder _,stake]
  field_simp
  constructor <;> intro h <;> linarith

private theorem test (w : System) (n : ℕ) (hn : 0 < n) :
    ∃ f : Input → Bool, Computable f ∧ (∀ z, fit w z (2*n) → f z = true) ∧
      ∀ z, f z = true → fit w z n := by
  let A := fun z => 0 < w.μ (chunk z) ∧ (n:ℝ)*mass w (lost w z) < stake w z
  let B := fun z => ¬0 < w.μ (chunk z) ∨ stake w z < 2*(n:ℝ)*mass w (lost w z)
  have hp := w.support.comp prim_chunk
  obtain ⟨hl,hu,_⟩ := names w
  have ha : REPred A := by
    refine re_and (re_prim hp) ?_
    simpa only [Nat.cast_one,one_mul] using re_scaled hu (stake_names w).1 (const n) (const 1)
  have hb : REPred B := by
    refine re_or (re_prim hp.not) ?_
    simpa only [Nat.cast_one,one_mul,Nat.cast_mul,Nat.cast_ofNat] using re_scaled (stake_names w).2 hl (const 1) (const (2*n))
  obtain ⟨L,R,hL,hR,h⟩ := race ha hb
  have cover (z) : L z ∨ R z := by
    apply (h z).2.2.1
    by_cases hm : 0 < w.μ (chunk z)
    · rcases lt_or_ge ((n:ℝ)*mass w (lost w z)) (stake w z) with lt|ge
      · exact .inl ⟨hm,lt⟩
      · have hs : 0 < stake w z := mul_pos (w.slack_pos _) hm
        exact .inr (.inr (by linarith))
    · exact .inr (.inl hm)
  have hc : ComputablePred L := ComputablePred.computable_iff_re_compl_re.mpr ⟨hL,
    hR.of_eq fun z => ⟨fun r l => (h z).2.2.2 ⟨l,r⟩,fun l => (cover z).resolve_left l⟩⟩
  refine ⟨_,hc.decide,fun z hz => decide_eq_true ?_,fun z hz => (fit_iff w z (by positivity)).mpr ?_⟩
  · obtain ⟨hp,hs⟩ := (fit_iff w z (by positivity)).mp hz
    exact (cover z).resolve_right (fun r => (((h z).2.1 r).resolve_left (not_not.mpr hp)).not_ge hs)
  · obtain ⟨hp,hs⟩ := (h z).1 (of_decide_eq_true hz); exact ⟨hp,hs.le⟩

theorem guards (w : System) : ∃ g : Check, Computable g ∧ Guard w g := by
  obtain ⟨i,hi,iy,ix⟩ := test w 8 (by decide)
  obtain ⟨r,hr,ry,rx⟩ := test w 4 (by decide)
  refine ⟨fun z => cond z.1 (i z.2) (r z.2),Computable.fst.cond (hi.comp Computable.snd)
    (hr.comp Computable.snd),?_⟩
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at iy ix ry rx
  exact ⟨iy,ix,ry,rx⟩

#print axioms guards
end UniversalPrior.Masked
