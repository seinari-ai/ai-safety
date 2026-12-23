import WhiteBox.ConeSeeds

/-! The first strictly positive mask already exposes the flat. Thus the
one-sided cost disappears as soon as the mixed patch budget is positive. -/

namespace WhiteBox
open Module
noncomputable section

namespace Wedge
variable {D B C I : Type} [Fintype B] {p q b f s : ℕ} (K : Wedge (Vec D))

/-- A zero positive mixture of rays cannot contain a strictly negative score. -/
theorem flat_of_mix {m : Vec B} (hm : ∀ i, 0 < m i) {x : B → Vec D}
    (hx : ∀ i, K.ray (x i)) (hz : mixPatch D m x = 0) (i : B) : x i ∈ K.flat := by
  have he : ∑ j, m j * K.score (x j) = 0 := by
    simpa [mixPatch] using congrArg K.score hz
  have h := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hm j).le (K.nonpos _ (hx j)))).mp he i (Finset.mem_univ _)
  exact K.vanishes _ (hx i) ((mul_eq_zero.mp h).resolve_left (hm i).ne')

variable [Fintype D] [Fintype I] {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}
  (cover : ∀ x, bad x → obs x = obs 0 → x ≠ 0 ∧ Sparse s x ∧ ∀ i, K.ray (x i))
  (realize : ∀ x, x ≠ 0 → Sparse s x → (∀ i, K.ray (x i)) →
    ∃ r : ℝ, bad (r • x) ∧ obs (r • x) = obs 0)
include cover realize

/-- The lower bound restricts to bad signals in the flat. For sufficiency,
use Cauchy masks, so every silent signal lies in the flat. -/
theorem mixed_positive (hp : 0 < p) :
    CanAudit (mixPatch D) obs bad I p q b f ↔ Fintype.card I ≤ b + f ∨
      min s (Fintype.card B) * finrank ℝ K.flat ≤ (f+1)*(q+p*finrank ℝ K.flat) := by
  classical
  constructor
  · let bad' (x : B → Vec D) := bad x ∧ ∀ i, x i ∈ K.flat
    have hh : Hidden obs bad' (signals (fun _ => K.flat) s) := by
      constructor
      · intro x hx ho
        obtain ⟨hn,⟨t,ht⟩,_⟩ := cover x hx.1 ho
        exact ⟨hn,t,hx.2,ht⟩
      · intro t x hx hn
        obtain ⟨r,hb,ho⟩ := realize x hn ⟨t,hx.2⟩ (fun i => K.contains _ (hx.1 i))
        exact ⟨r,⟨hb,fun i => K.flat.smul_mem r (hx.1 i)⟩,ho⟩
    rintro ⟨d,hc,hd⟩
    exact (mixed_law (I := I) (p := p) (q := q) (b := b) (f := f) hh).mp
      ⟨d,hc,fun x hx => hd x hx.1⟩
  · rw [normal_form]
    rintro (he|hn)
    · obtain ⟨L,_,hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
        (n := Fintype.card I - b) (by simp)
      refine ⟨L,fun _ => ∅,0,by omega,by simp,fun J hJ hj => ?_⟩
      have := Finset.card_le_card hJ
      omega
    let l := min s (Fintype.card B) - (f+1)*p
    obtain ⟨S,hS,hm,hc⟩ := mixed_design K.flat (B := B) (I := I) (s := s) (p := p)
      (f := f) l (by omega)
    let T := {J : Finset I // J.card = f+1} × Small B s
    let V (t : T) := residual (mixPatch D) (signals (fun _ => K.flat) s t.2) S t.1.val
    let slots (t : T) := t.1.val ×ˢ (Finset.univ : Finset (Fin q))
    have hd (t : T) : finrank ℝ (V t) ≤ (slots t).card := by
      rw [show (slots t).card = (f+1)*q by simp [slots,t.1.property]]
      refine (hc _ t.1.property t.2).trans ?_
      unfold l
      rw [Nat.sub_mul,Nat.sub_le_iff_le_add,Nat.mul_assoc]
      rwa [Nat.mul_add] at hn
    obtain ⟨a,ha⟩ := (simultaneous_iff slots V).mpr hd
    refine ⟨Finset.univ,S,fun i j => a (i,j),by simp,hS,fun J _ hj x hx ho hz => ?_⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hj)
    obtain ⟨m,hmi,hm'⟩ := hm hp i
    obtain ⟨hnx,⟨t,ht⟩,hr⟩ := cover x hx ho
    obtain ⟨J',hJ',hj'⟩ := Finset.exists_subset_card_eq hj
    let z : T := (⟨J',hj'⟩,t)
    refine hnx (ha z x ⟨⟨K.flat_of_mix hm' hr (hz.1 i hi m hmi),ht⟩,
      fun k hk => hz.1 k (hJ' hk)⟩ ?_)
    exact fun ij hij => hz.2 _ (hJ' (Finset.mem_product.mp hij).1) ij.2

/-- With no patches the scalar price includes the exposing slot. -/
theorem mixed_zero : CanAudit (mixPatch D) obs bad I 0 q b f ↔
    Fintype.card I ≤ b + f ∨ K.price (min s (Fintype.card B)) ≤ (f+1)*q := by
  classical
  have ht {A A' : Type} (P : A → (B → Vec D) →ₗ[ℝ] Vec D)
      (Q : A' → (B → Vec D) →ₗ[ℝ] Vec D) :
      CanAudit P obs bad I 0 q b f → CanAudit Q obs bad I 0 q b f := by
    rw [normal_form,normal_form]
    rintro ⟨L,S,a,hL,hS,ha⟩
    refine ⟨L,fun _ => ∅,a,hL,by simp,fun J hJ hj x hx ho hz =>
      ha J hJ hj x hx ho ⟨fun i _ j hij => ?_,hz.2⟩⟩
    exact (Nat.not_lt_of_ge (hS i) (Finset.card_pos.mpr ⟨j,hij⟩)).elim
  rw [show CanAudit (mixPatch D) obs bad I 0 q b f ↔
    CanAudit (localPatch (Vec D)) obs bad I 0 q b f from ⟨ht _ _,ht _ _⟩,
    K.local_coalition cover realize]
  constructor
  · rintro ⟨L,S,hL,hS,hc⟩
    by_cases he : Fintype.card I ≤ b+f
    · exact Or.inl he
    obtain ⟨J,hJ,hj⟩ := Finset.exists_subset_card_eq (show f+1 ≤ L.card by omega)
    have hz (i) : S i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS i))
    have hu : J.biUnion S = ∅ := by ext i; simp [hz]
    exact Or.inr (by simpa [hu] using hc J hJ hj)
  · intro h
    obtain ⟨L,_,hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
      (n := Fintype.card I - b) (by simp)
    refine ⟨L,fun _ => ∅,by omega,by simp,fun J hJ hj => ?_⟩
    have := Finset.card_le_card hJ
    have hu : J.biUnion (fun _ => (∅ : Finset B)) = ∅ := by ext i; simp
    simpa [hu] using h.resolve_left (by omega)

end Wedge

namespace Trial
variable {F D J I : Type} [Fintype F] [Fintype D] [Fintype J] [Fintype I]
  {R : SAE D J} {w : Trial F D (Vec J)} (h : w.Regular) (hm : w.monitor = R.monitor)
  {p q b f : ℕ}
include h hm

theorem off_sae_mixed (he : 0 < w.ε) (hg : w.g^w.L ≠ 0) (hp : 0 < p) :
    CanAudit (mixPatch D) w.report w.Off I p q b f ↔ Fintype.card I ≤ b+f ∨
      min w.s ((Fintype.card F).choose w.k) * finrank ℝ R.cone.flat ≤
        (f+1)*(q+p*finrank ℝ R.cone.flat) := by
  obtain ⟨hc,hr⟩ := off_rays h hm he hg
  rw [← show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count]
  exact R.cone.mixed_positive hc hr hp

theorem sharp_sae_mixed {δ : ℝ} (hs : R.StrictSlack δ) (he : δ ≤ w.ε)
    (reach : w.margin ≤ w.gain * δ) (hp : 0 < p) :
    CanAudit (mixPatch D) w.report w.Bad I p q b f ↔ Fintype.card I ≤ b+f ∨
      min w.s ((Fintype.card F).choose w.k) * finrank ℝ R.cone.flat ≤
        (f+1)*(q+p*finrank ℝ R.cone.flat) := by
  obtain ⟨hc,hr⟩ := bad_rays h hm hs he reach
  rw [← show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count]
  exact R.cone.mixed_positive hc hr hp

end Trial
end
end WhiteBox
