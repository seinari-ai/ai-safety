import Pure.UniversalPrior.Demand
import Pure.UniversalPrior.MuRandom

/-! Effective choice of a positive split and one early cylinder for a
computable atomless source. No decision of zero mass is needed. -/
namespace UniversalPrior
open Filter
open scoped Topology

namespace Atomless
abbrev Plan := Word × Bool × Word × List Word
noncomputable def e (j : ℕ) : ℝ := 1 / (2:ℝ)^(j+5)

structure Good (μ : Word → ℝ) (j : ℕ) (x : Word) (p : Plan) : Prop where
  pos : 0 < μ x
  ext : x <+: p.1
  high : (1 - e j) * μ x < μ p.1
  nearHalf : (1/2-e j) * μ p.1 < μ (p.1 ++ [p.2.1])
  other : 0 < μ (p.1 ++ [!p.2.1])
  early : p.1 ++ [p.2.1] <+: p.2.2.1
  lo : e j * μ x / 3 < μ p.2.2.1
  hi : μ p.2.2.1 < e j * μ x
  free : Demand.Free (p.2.2.1 :: p.2.2.2)
  down : ∀ u ∈ p.2.2.1 :: p.2.2.2, x <+: u ∧ x.length < u.length
  align : ∀ u ∈ p.2.2.1 :: p.2.2.2, ¬ u <+: p.1
  total : ((p.2.2.1 :: p.2.2.2).map μ).sum = μ x

variable {μ : Word → ℝ}

theorem e_pos (j : ℕ) : 0 < e j := by unfold e; positivity

theorem e_le (j : ℕ) : e j ≤ 1/32 := by
  unfold e
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num : (32:ℝ) ≤ 2^5) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The same strict choice works at every precision, and in particular
leaves enough room for the early cell at any scale. -/
theorem Good.heavy {j x p} (g : Good μ j x p) : μ p.1 / 3 < μ (p.1 ++ [p.2.1]) := by
  have hy := (mul_pos (show 0 < 1-e j by linarith [e_le j]) g.pos).trans g.high
  linarith [g.nearHalf,mul_le_mul_of_nonneg_right (e_le j) hy.le]

/-- If every node above a positive threshold has a child still above it,
branch extraction gives an atom. -/
private theorem cutoff (ha : Atomless μ) (x : Word) {c : ℝ} (hc : 0 < c) (hx : c ≤ μ x) :
    ∃ y, x <+: y ∧ c ≤ μ y ∧ ∀ b : Bool, μ (y ++ [b]) < c := by
  by_contra! bad
  have go (w : Word) (hw : c ≤ μ (x ++ w)) : ∃ a < 2^1, c ≤ μ (x ++ (w ++ bits 1 a)) := by
    obtain ⟨b,hb⟩ := bad _ (List.prefix_append x w) hw
    rw [List.append_assoc] at hb
    cases b
    · exact ⟨0, by decide, by simpa using hb⟩
    · exact ⟨1, by decide, by simpa [bits] using hb⟩
  obtain ⟨β,hβ⟩ := branch 1 Nat.one_pos (fun w => c ≤ μ (x ++ w)) (by simpa) go
  let α (i : ℕ) := x[i]?.getD (β (i - x.length))
  have he (n : ℕ) : pref α (x.length+n) = x ++ pref β n := by
    induction n with
    | zero =>
      simp only [Nat.add_zero, pref, List.ofFn_zero, List.append_nil]
      refine List.ext_getElem List.length_ofFn (fun i hi h => ?_)
      simp [α]
    | succ n ih =>
      rw [← Nat.add_assoc, pref_succ, ih, pref_succ]
      simp [α]
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((ha α).eventually (gt_mem_nhds hc))
  have ht := hn (x.length+n) (Nat.le_add_left ..)
  rw [he] at ht
  exact ht.not_ge (by simpa using hβ n)

private theorem choose_child (h : Source μ) (x : Word) :
    ∃ b : Bool, μ x ≤ 2 * μ (x ++ [b]) := by
  by_contra! hh
  linarith [h.step x, hh false, hh true]

/-- Candidate data: the path from x to y, the chosen bit, and the path from
the chosen child to the early cell. All real comparisons are strict. -/
private abbrev Path := Word × Bool × Word
private def target (x : Word) (p : Path) := x ++ p.1 ++ [p.2.1] ++ p.2.2
private def Valid (μ : Word → ℝ) (j : ℕ) (x : Word) (p : Path) : Prop :=
  let y := x ++ p.1
  let z := y ++ [p.2.1]
  (1-e j) * μ x < μ y ∧ (1/2-e j) * μ y < μ z ∧ μ z < μ y ∧
    e j * μ x / 3 < μ (target x p) ∧ μ (target x p) < e j * μ x

private theorem exists_path (h : Source μ) (ha : Atomless μ) (j : ℕ) (x : Word) (hx : 0 < μ x) :
    ∃ p, Valid μ j x p := by
  have he := e_pos j
  have small := mul_le_mul_of_nonneg_right (e_le j) hx.le
  have ep := mul_pos he hx
  obtain ⟨y, ⟨v,rfl⟩, hy, hc⟩ := cutoff ha x (c := (1-e j/2) * μ x) (by linarith) (by linarith)
  obtain ⟨b,hb⟩ := choose_child h (x ++ v)
  obtain ⟨u, ⟨t,rfl⟩, hu, hd⟩ := cutoff ha (x ++ v ++ [b]) ep (by linarith)
  obtain ⟨d,hg⟩ := choose_child h (x ++ v ++ [b] ++ t)
  refine ⟨(v,b,t ++ [d]), ?_⟩
  simp only [Valid, target, ← List.append_assoc]
  have hypos : 0 < μ (x ++ v) := by linarith
  exact ⟨by linarith, by linarith [mul_pos he hypos], (hc b).trans_le hy, by linarith, hd d⟩

/-- Refining the distinguished cell leaves its sibling in the partition. -/
private def refineCell (s : Word × List Word) (b : Bool) : Word × List Word :=
  (s.1 ++ [b], (s.1 ++ [!b]) :: s.2)

private def sides (x t : Word) := (t.foldl refineCell (x, [])).2

private theorem partition (h : Source μ) (x t : Word) :
    Demand.Free ((x ++ t) :: sides x t) ∧ (∀ u ∈ sides x t, x <+: u) ∧
    (((x ++ t) :: sides x t).map μ).sum = μ x := by
  have first (v : Word) : (v.foldl refineCell (x, [])).1 = x ++ v := by
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ih => simp [List.foldl_append, refineCell, ih]
  induction t using List.reverseRecOn with
  | nil => simp [sides, Demand.Free]
  | append_singleton t b ih =>
    have hs : sides x (t ++ [b]) = ((x ++ t) ++ [!b]) :: sides x t := by
      simp [sides, List.foldl_append, refineCell, first]
    rw [hs, ← List.append_assoc]
    obtain ⟨hf,hp,hm⟩ := ih
    obtain ⟨ho,hf⟩ := List.pairwise_cons.mp hf
    have sep (c : Bool) (u : Word) (hu : u ∈ sides x t) :
        ¬ (x ++ t) ++ [c] <+: u ∧ ¬ u <+: (x ++ t) ++ [c] := by
      have pre := List.prefix_append (x ++ t) [c]
      refine ⟨fun a => (ho u hu).1 (pre.trans a), fun a => ?_⟩
      rcases le_total u.length (x ++ t).length with hl | hl
      · exact (ho u hu).2 (List.prefix_of_prefix_length_le a pre hl)
      · exact (ho u hu).1 (List.prefix_of_prefix_length_le pre a hl)
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨sep (!b),hf⟩⟩, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · cases b <;> simp [List.prefix_append_right_inj]
      · exact sep b u hu
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      · exact hp u hu
    · simp only [List.map_cons,List.sum_cons] at hm ⊢
      cases b <;> simp only [Bool.not_true, Bool.not_false] <;> linarith [h.step (x ++ t)]

private def trail (p : Path) := p.1 ++ [p.2.1] ++ p.2.2
private def plan (x : Word) (p : Path) : Plan :=
  (x ++ p.1, p.2.1, target x p, sides x (trail p))

private theorem good (h : Source μ) {j x p} (hv : Valid μ j x p) : Good μ j x (plan x p) := by
  obtain ⟨hy,hb,ho,hl,hu⟩ := hv
  have hx := pos_of_mul_pos_right ((h.nonneg _).trans_lt hu) (e_pos j).le
  have ht : target x p = x ++ trail p := by simp [trail,target]
  have hp : x ++ p.1 ++ [p.2.1] <+: target x p := List.prefix_append _ _
  have pre := (List.prefix_append (x ++ p.1) [p.2.1]).trans hp
  have len : (x ++ p.1).length < (target x p).length := by
    have := hp.length_le; simp only [List.length_append,List.length_singleton] at this ⊢; omega
  obtain ⟨hf,he,hm⟩ := partition h x (trail p)
  rw [← ht] at hf hm
  have align (u) (hu : u ∈ target x p :: sides x (trail p)) : ¬ u <+: x ++ p.1 := by
    rcases List.mem_cons.mp hu with rfl | hh
    · exact fun e => len.not_ge e.length_le
    · exact fun e => (List.pairwise_cons.mp hf).1 _ hh |>.2 (e.trans pre)
  refine ⟨hx,List.prefix_append _ _,hy,hb,?_,hp,hl,hu,hf,?_,align,hm⟩
  · change 0 < μ (x ++ p.1 ++ [!p.2.1])
    cases hh : p.2.1 <;> rw [hh] at ho <;> simp only [Bool.not_false, Bool.not_true] <;>
      linarith [h.step (x ++ p.1)]
  · intro u hu
    have hn := align _ hu
    have pref : x <+: u := (List.mem_cons.mp hu).elim
      (fun e => e.symm ▸ (List.prefix_append _ _).trans pre) (he u)
    exact ⟨pref, lt_of_le_of_ne pref.length_le fun eq => hn
      ((pref.eq_of_length eq).symm ▸ List.prefix_append x p.1)⟩

open Primrec

private theorem prim_plan : Primrec₂ plan := by
  have hv : Primrec (fun p : Word × Path => p.1 ++ p.2.1) := list_append.comp fst (fst.comp snd)
  have hb : Primrec (fun p : Word × Path => p.2.2.1) := fst.comp (snd.comp snd)
  have hu : Primrec (fun p : Word × Path => p.2.2.2) := snd.comp (snd.comp snd)
  have ht : Primrec (fun p : Word × Path => trail p.2) :=
    list_append.comp (list_concat.comp (fst.comp snd) hb) hu
  have hr : Primrec₂ refineCell := (list_concat.comp (fst.comp fst) snd).pair
    (list_cons.comp (list_concat.comp (fst.comp fst) (Primrec.not.comp snd)) (snd.comp fst))
  exact hv.pair (hb.pair ((list_append.comp (list_concat.comp hv hb) hu).pair
    (snd.comp (list_foldl (h := fun _ z => refineCell z.1 z.2) ht (fst.pair (const []))
      (Primrec.comp hr snd)))))

theorem re_and {X : Type} [Primcodable X] {P Q : X → Prop} (hp : REPred P) (hq : REPred Q) :
    REPred (fun x => P x ∧ Q x) := by
  obtain ⟨a, ha, h⟩ := re_iff_prim_witness.mp hp
  obtain ⟨b, hb, g⟩ := re_iff_prim_witness.mp hq
  refine re_iff_prim_witness.mpr ⟨_, Primrec.and.comp
    (ha.comp (fst.pair (fst.comp (unpair.comp snd))))
    (hb.comp (fst.pair (snd.comp (unpair.comp snd)))), ?_⟩
  intro x
  simp only [h, g, Bool.and_eq_true]
  exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨Nat.pair i j, by simp [hi,hj]⟩,
    fun ⟨k,hk,hk'⟩ => ⟨⟨_,hk⟩,⟨_,hk'⟩⟩⟩

private theorem re_valid (h : Source μ) :
    REPred (fun z : (ℕ × Word) × Path => Valid μ z.1.1 z.1.2 z.2) := by
  let X := (ℕ × Word) × Path
  have hx : Primrec (fun z : X => z.1.2) := snd.comp fst
  have hy := list_append.comp hx (fst.comp snd)
  have hz := list_concat.comp hy (fst.comp (snd.comp snd))
  have hw := list_append.comp hz (snd.comp (snd.comp snd))
  have hn : Primrec (fun z : X => 2^(z.1.1+5)) := prim_pow2.comp (nat_add.comp (fst.comp fst) (const 5))
  have nh (z : X) : 1 < 2^(z.1.1+5) := one_lt_pow₀ (by decide) (by omega)
  have h1 := h.re_compare h.lower hx hy (nat_sub.comp hn (const 1)) hn
  have h2 := h.re_compare h.lower hy hz (nat_sub.comp hn (const 2)) (nat_mul.comp (const 2) hn)
  have h3 := h.re_compare h.lower hz hy (const 1) (const 1)
  have h4 := h.re_compare h.lower hx hw (const 1) (nat_mul.comp (const 3) hn)
  have h5 := h.re_compare h.lower hw hx hn (const 1)
  refine (re_and h1 (re_and h2 (re_and h3 (re_and h4 h5)))).of_eq ?_
  intro z
  simp only [Valid, target, e, Nat.cast_sub (nh z).le,
    Nat.cast_sub (show 2 ≤ 2^(z.1.1+5) from nh z), Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_mul, one_mul]
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ ?_))) <;>
    field_simp

theorem re_pull {X Y : Type} [Primcodable X] [Primcodable Y] {P : X → Prop} {f : Y → X}
    (h : REPred P) (hf : Primrec f) : REPred (fun y => P (f y)) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp h
  exact re_iff_prim_witness.mpr ⟨_,hb.comp ((hf.comp fst).pair snd),fun y => he (f y)⟩

/-- Uniformize an enumerable relation by its least successful certificate.
An arbitrary primitive recursive map can read the selected witness. -/
theorem select {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Inhabited Y]
    {P : X × Y → Prop} {f : X → Y → Z} (h : REPred P) (hf : Primrec₂ f) :
    ∃ D : X → Z → Prop, REPred (fun z : X × Z => D z.1 z.2) ∧
      (∀ x, (∃ y, P (x,y)) → ∃! z, D x z) ∧ (∀ x z, D x z → ∃ y, P (x,y) ∧ f x y = z) := by
  classical
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp h
  let arg (n : ℕ) := (@Encodable.decode Y _ n.unpair.1).getD default
  let test (n : ℕ) (x : X) := b ((x,arg n),n.unpair.2) = true
  let first (n : ℕ) (x : X) := test n x ∧ ∀ m < n, ¬ test m x
  let D := fun x z => ∃ n, first n x ∧ f x (arg n) = z
  have hw : Primrec arg := option_getD_default.comp (Primrec.decode.comp (fst.comp unpair))
  have ht : PrimrecRel test := Primrec.eq.comp
    (hb.comp ((snd.pair (hw.comp fst)).pair (snd.comp (unpair.comp fst)))) (const true)
  have hfirst : PrimrecRel first := PrimrecPred.and ht
    ((ht.not.forall_mem_list.comp (list_range.comp fst) snd).of_eq (by simp))
  refine ⟨D, ?_, ?_, ?_⟩
  · have hp : PrimrecPred (fun z : (X × Z) × ℕ => first z.2 z.1.1 ∧ f z.1.1 (arg z.2) = z.1.2) :=
      (hfirst.comp snd (fst.comp fst)).and
        (Primrec.eq.comp (hf.comp (fst.comp fst) (hw.comp snd)) (snd.comp fst))
    exact re_iff_prim_witness.mpr ⟨_,hp.decide,fun z => by simp only [decide_eq_true_eq,D]⟩
  · rintro x ⟨p,hp⟩
    have hex : ∃ n, test n x := by
      obtain ⟨k,hk⟩ := (he (x,p)).mp hp
      exact ⟨Nat.pair (Encodable.encode p) k, by
        simpa only [test,arg,Nat.unpair_pair,Encodable.encodek,Option.getD_some] using hk⟩
    have hwinner : first (Nat.find hex) x := ⟨Nat.find_spec hex, fun _ => Nat.find_min hex⟩
    refine ⟨_, ⟨Nat.find hex,hwinner,rfl⟩, ?_⟩
    rintro _ ⟨n,hn,rfl⟩
    have heq : Nat.find hex = n := le_antisymm (Nat.find_min' hex hn.1)
      (le_of_not_gt fun lt => hn.2 _ lt (Nat.find_spec hex))
    rw [heq]
  · rintro x z ⟨n,hn,rfl⟩
    exact ⟨arg n,(he (x,arg n)).mpr ⟨_,hn.1⟩,rfl⟩

/-- Race all paths and witnesses. The least *certificate number* wins, so
no zero test is needed for a path that fails one of the strict comparisons. -/
theorem plans (h : Source μ) (ha : Atomless μ) :
    ∃ Picks : ℕ → Word → Plan → Prop,
      REPred (fun z : ℕ × Word × Plan => Picks z.1 z.2.1 z.2.2) ∧
      (∀ j x, 0 < μ x → ∃! p, Picks j x p) ∧
      (∀ j x p, Picks j x p → Good μ j x p) := by
  obtain ⟨D,hd,hu,hg⟩ := select (f := fun z => plan z.2) (re_valid h)
    (prim_plan.comp (snd.comp fst) snd)
  refine ⟨fun j x => D (j,x), re_pull hd ((fst.pair (fst.comp snd)).pair (snd.comp snd)),
    fun j x hx => hu (j,x) (exists_path h ha j x hx), ?_⟩
  intro j x p hp
  obtain ⟨q,hq,rfl⟩ := hg _ _ hp
  exact good h hq

end Atomless
end UniversalPrior
