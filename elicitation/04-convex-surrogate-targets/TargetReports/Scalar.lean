import TargetReports.Abstention
import Mathlib.Analysis.Convex.Slope

/-! A scalar report orders three pure laws. Balance the outer two slopes
at the middle site's report. The resulting two-point law never accepts the
middle label. This covers arbitrary convex domains and unattained risks. -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Targets.Reject

variable {Y U E : Type*} [Fintype Y] {τ : ℝ}

theorem support_between {S : Set ℝ} {f : ℝ → ℝ} (h : ConvexOn ℝ S f) {a b c : S}
    (hab : a.val < b.val) (hbc : b.val < c.val) :
    ∃ s : ℝ, ∀ x : S, s * (x.val-b.val) ≤ f x.val - f b.val := by
  let A := {t : ℝ | ∃ x : S, x.val < b.val ∧ t = (f b.val - f x.val)/(b.val - x.val)}
  have ha : A.Nonempty := ⟨_,a,hab,rfl⟩
  have hu (x : S) (hx : b.val < x.val) : (f x.val - f b.val)/(x.val - b.val) ∈ upperBounds A := by
    rintro _ ⟨y,hy,rfl⟩
    exact h.slope_mono_adjacent y.property x.property hy hx
  refine ⟨sSup A,fun x => ?_⟩
  rcases lt_trichotomy x.val b.val with hx|hx|hx
  · have he := (div_le_iff₀ (sub_pos.mpr hx)).mp
      (le_csSup ⟨_,hu c hbc⟩ (show _ ∈ A from ⟨x,hx,rfl⟩))
    linarith
  · rw [hx]; simp
  exact (le_div_iff₀ (sub_pos.mpr hx)).mp (csSup_le ha (hu x hx))

def point (i : Y) : Law Y := ⟨Pi.single i 1,by
  intro j; simp only [Pi.single_apply]; split <;> norm_num, by simp⟩

theorem unique (hτ : τ < 1) (i : Y) : goal τ (point i) = {some i} := by
  apply strict_winners
  intro a ha
  cases a with
  | none => simpa [score,point] using hτ
  | some j =>
    have : j ≠ i := fun h => ha (congrArg some h)
    simp [score,point,this]

theorem evaluation (i : Y) (L : Loss Y U) (u : U) : risk L (obs (point i)) u = L i u := by
  simp [obs,point,risk,Pi.single_apply]

theorem sites {L : Loss Y U} {ψ : U → Option Y} (hτ : τ < 1)
    (h : Indirect obs (goal τ) L ψ ∨ Calibrated obs (goal τ) L ψ) :
    ∃ u : Y → U, (∀ i, ψ (u i) = some i) ∧ ∀ i j, i ≠ j → L i (u i) < L i (u j) := by
  have hi (i : Y) : ∃ v : U, ∀ w, L i w ≤ L i v → ψ w = some i := by
    rcases h with he|hc
    · obtain ⟨⟨v,hv⟩,ht⟩ := he (point i)
      rw [unique hτ i] at ht
      exact ⟨v,fun w hw => ht w fun z => (evaluation i L w).trans_le
        (hw.trans ((evaluation i L v).symm.trans_le (hv z)))⟩
    obtain ⟨v,δ,hδ,hv⟩ := (hc (point i)).2
    rw [unique hτ i] at hv
    refine ⟨v,fun w hw => by_contra fun hn => ?_⟩
    have hg := hv w hn
    rw [evaluation,evaluation] at hg; linarith
  choose u hu using hi
  have he (i) := hu i _ le_rfl
  exact ⟨u,he,fun i j hij => lt_of_not_ge fun hn =>
    hij (Option.some.inj ((hu i _ hn).symm.trans (he j)))⟩

theorem middle {f : Y → ℝ} (hf : Function.Injective f) (hy : 3 ≤ Fintype.card Y) :
    ∃ i j k : Y, f i < f j ∧ f j < f k := by
  let _ : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
  obtain ⟨k,_,hk⟩ := univ.exists_max_image f univ_nonempty
  have hp : ({i,k} : Finset Y)ᶜ.Nonempty := by
    rw [← card_pos,card_compl]; have := card_insert_le i {k}; rw [card_singleton] at this; omega
  obtain ⟨j,hj⟩ := hp
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hj
  exact ⟨i,j,k,lt_of_le_of_ne (hi j (mem_univ j)) (hf.ne (Ne.symm hj.1)),
    lt_of_le_of_ne (hk j (mem_univ j)) (hf.ne hj.2)⟩

theorem impossible_scalar (hτ : τ < 1) (hy : 3 ≤ Fintype.card Y) :
    ¬ Via obs (goal (Y := Y) τ) ℝ := by
  rintro ⟨S,L,ψ,hL,h⟩
  obtain ⟨u,hu,hlt⟩ := sites hτ h
  let f (i) := (u i).val
  have hinj : Function.Injective f := fun i j he => Option.some.inj
    ((hu i).symm.trans ((congrArg ψ (Subtype.ext he)).trans (hu j)))
  obtain ⟨i,j,k,hij,hjk⟩ := middle hinj hy
  have hne : i ≠ j := fun he => hij.ne (congrArg f he)
  have hne' : k ≠ j := fun he => hjk.ne (congrArg f he.symm)
  obtain ⟨a,ha⟩ := support_between (hL.section_convex i) hij hjk
  obtain ⟨b,hb⟩ := support_between (hL.section_convex k) hij hjk
  have h₁ : L i (f i) < L i (f j) := hlt _ _ hne
  have h₂ : L k (f k) < L k (f j) := hlt _ _ hne'
  have hap : 0 < a := pos_of_mul_neg_left (lt_of_le_of_lt (ha (u i)) (sub_neg.mpr h₁))
    (sub_neg.mpr hij).le
  have hbn : b < 0 := neg_of_mul_neg_left (lt_of_le_of_lt (hb (u k)) (sub_neg.mpr h₂))
    (sub_pos.mpr hjk).le
  let t := (-b)/(a-b)
  let s := a/(a-b)
  have hd : 0 < a-b := by linarith
  have ht : 0 < t := div_pos (neg_pos.mpr hbn) hd
  have hs : 0 < s := div_pos hap hd
  have hsum : t+s=1 := by unfold t s; field_simp; ring
  have hbal : t*a+s*b=0 := by unfold t s; field_simp; ring
  let v := t • obs (point i) + s • obs (point k)
  let p : Law Y := ⟨v,fun y => add_nonneg (mul_nonneg ht.le ((point i).property.1 y))
    (mul_nonneg hs.le ((point k).property.1 y)),by
      simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
      simp only [obs,(point i).property.2,(point k).property.2,mul_one,hsum]⟩
  let M := Domain.within S L
  have he (z : S) : risk M (obs p) z = t * L i z.val + s * L k z.val := by
    change risk M v z = _
    rw [show v = _ + _ from rfl,risk_add,risk_smul,risk_smul,evaluation,evaluation]
    rfl
  have hbest : Best M (obs p) (u j) := by
    intro z; rw [he,he]
    have hl := add_le_add (mul_le_mul_of_nonneg_left (ha z) ht.le)
      (mul_le_mul_of_nonneg_left (hb z) hs.le)
    linarith [congrArg (· * (z.val - (u j).val)) hbal]
  have hc : ψ (u j) ∈ goal τ p := by
    rcases h with he|hc
    · exact (he p).2 _ hbest
    obtain ⟨w,δ,hδ,hw⟩ := (hc p).2
    by_contra hn
    exact (not_lt_of_ge (hbest w)) (lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (hw _ hn))
  rw [hu] at hc
  have hb' : p.val i ≤ p.val j := hc (some i)
  simp [p,v,obs,point,hne.symm,hne'.symm,
    show i ≠ k from fun he => (hij.trans hjk).ne (congrArg f he),ht.not_ge] at hb'

/-- A nonconstant rejection decision with ≥3 labels always needs a plane. -/
theorem two_le [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hτ : τ < 1) (hy : 3 ≤ Fintype.card Y) (h : Via obs (goal (Y := Y) τ) E) :
    2 ≤ finrank ℝ E := by
  have h₁ := lower (m := 2) (by omega) (by omega) (by push_cast; linarith) h
  by_contra! hn
  exact impossible_scalar hτ hy (h.rebase (LinearEquiv.ofFinrankEq E ℝ
    (by rw [finrank_self]; omega)))

end ConvexReports.Targets.Reject
