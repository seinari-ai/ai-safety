import Pure.UniversalPrior.WeakGuardDefs
import Pure.UniversalPrior.WeakGuard

/-! A trial enumerates a fixed-depth layer, excluding prior cuts and respecting
all active bans. Each eligible paid word occurs exactly once. -/
namespace UniversalPrior.Weak
open Primrec
open scoped Classical

abbrev TrialArgs (X : Type) := ℕ × Round × List Word × List Hole × Hole × X

def eligible (i : ℕ) (v : Round) (c : List Word) (l : List Hole) (h : Hole) (y : Word) : Prop :=
  y.length = h.2 ∧ h.1 <+: y ∧ v.1 <+: y ∧ (∀ a ∈ c, ¬ a <+: y) ∧
    (∀ b ∈ l, b.1 <+: y → early i (y.take b.2) <+: y)

theorem prim_eligible : PrimrecPred (fun z : TrialArgs Word =>
    eligible z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have hb : PrimrecRel (fun (b : Hole) (p : ℕ × Word) => b.1 <+: p.2 → early p.1 (p.2.take b.2) <+: p.2) := by
    have hy : Primrec (fun z : Hole × ℕ × Word => z.2.2) := snd.comp snd
    exact ((prim_prefix.comp (fst.comp fst) hy).not.or
      (prim_prefix.comp (prim_early.comp (fst.comp snd) (list_take.comp (snd.comp fst) hy)) hy)).of_eq
        (by simp [imp_iff_not_or])
  have hu : Primrec (fun z : TrialArgs Word => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hy := snd.comp hu
  exact (Primrec.eq.comp (list_length.comp hy) (snd.comp (fst.comp hu))).and
    ((prim_prefix.comp (fst.comp (fst.comp hu)) hy).and ((prim_prefix.comp (fst.comp (fst.comp snd)) hy).and
    ((prim_prefix.not.forall_mem_list.comp (fst.comp (snd.comp snd)) hy).and
    (hb.forall_mem_list.comp (fst.comp (snd.comp (snd.comp snd))) (fst.pair hy)))))

variable {i : ℕ} {v : Round} {c : List Word} {l : List Hole} {h : Hole} {y : Word}

theorem eligible_of_mem (hs : h.1.length ≤ h.2) (hv : v.1.length ≤ h.2)
    (hl : ∀ b ∈ l, b.2 + span i ≤ h.2) {α : Path} (ha : α ∈ localZone v c ∩ clear i l)
    (hx : α ∈ cyl h.1) : eligible i v c l h (pref α h.2) := by
  have mem (n) : α ∈ cyl (pref α n) := by change pref α (pref α n).length = _; simp [pref]
  refine ⟨List.length_ofFn,prefix_at hx hs,prefix_at ha.1.1 hv,
    fun a h₁ h₂ => ha.1.2 a h₁ (sub_cyl h₂ (mem _)),?_⟩
  intro b hb hp
  have he : α ∈ cyl (early i (pref α b.2)) := by
    by_contra hn; exact ha.2 b hb ⟨sub_cyl hp (mem _),hn⟩
  have hd := hl b hb
  have ht := List.prefix_iff_eq_take.mp (prefix_at (mem b.2) (k := h.2) (by simp [pref]; omega))
  rw [show (pref α b.2).length = b.2 from List.length_ofFn] at ht
  rw [← ht]; exact prefix_at he (by rw [early_length]; simpa [pref] using hd)

abbrev PayCheck := (ℕ × Round × Word) × ℕ → Bool

private def pays (b : PayCheck) (y : Word) (z : TrialArgs ℕ) :=
  eligible z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 y ∧ b ((z.1,z.2.1,y),z.2.2.2.2.2) = true

noncomputable def payList (b : PayCheck) (i : ℕ) (v : Round) (c : List Word) (l : List Hole)
    (h : Hole) (t : ℕ) : List Word :=
  (layerWords h.2).filter fun w => decide (pays b w (i,v,c,l,h,t))

variable {b : PayCheck} {t : ℕ}

theorem prim_payList (hb : Primrec b) : Primrec (fun z : TrialArgs ℕ =>
    payList b z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have hu : Primrec (fun z : TrialArgs ℕ => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hn := snd.comp (fst.comp hu)
  have hp : PrimrecRel (pays b) := by
    have hi : Primrec (fun z : Word × TrialArgs ℕ => z.2.1) := fst.comp snd
    have hv : Primrec (fun z : Word × TrialArgs ℕ => z.2.2.1) := fst.comp (snd.comp snd)
    have hc : Primrec (fun z : Word × TrialArgs ℕ => z.2.2.2) := snd.comp (snd.comp snd)
    exact (prim_eligible.comp (hi.pair (hv.pair ((fst.comp hc).pair
      ((fst.comp (snd.comp hc)).pair ((fst.comp (hu.comp snd)).pair fst)))))).and
      (Primrec.eq.comp (hb.comp ((hi.pair (hv.pair fst)).pair (snd.comp (hu.comp snd)))) (const true))
  exact hp.listFilter.comp (prim_layerWords.comp hn) .id

theorem mem_payList : y ∈ payList b i v c l h t ↔ eligible i v c l h y ∧ b ((i,v,y),t) = true := by
  simp only [payList,List.mem_filter]
  change _ ↔ pays b y (i,v,c,l,h,t)
  refine ⟨fun h => of_decide_eq_true h.2,fun hv => ⟨?_,decide_eq_true hv⟩⟩
  exact in_layerWords.mpr hv.1.1

theorem nodup_payList : (payList b i v c l h t).Nodup :=
  (nodup_layerWords _).filter _

end UniversalPrior.Weak
