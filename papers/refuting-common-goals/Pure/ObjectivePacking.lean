import Pure.ObjectiveEnvelope

/-! Dual packing for interval covers: if n rows cannot cover a strip,
there are n+1 ordered parameters with no two consecutive ones hit by the
same signed row. Taking first misses handles endpoints of open intervals. -/
namespace ObjectiveTransport.Envelope
open Finset Margin
noncomputable section
variable {X : Type} (f : X → Row) {a b c d e m : ℝ}

def Covered (a b : ℝ) (n : ℕ) := ∃ I : Finset X, I.card ≤ n ∧
  ∀ t ∈ Set.Icc a b, ∃ i ∈ I, (f i).hit t

def apart (a b : ℝ) := ∀ i, ¬ ((f i).hit a ∧ (f i).hit b)

def Peaks (a b e : ℝ) := ∀ t ∈ Set.Icc a b, ∃ i, (f i).peak t e

theorem packing [Fintype X] (he : 0 < e) (n : ℕ) (ab : a ≤ b) (h : Peaks f a b e)
    (no : ¬ Covered f a b n) : ∃ p : ℕ → ℝ, p 0 = a ∧ p n ≤ b ∧
      ∀ i < n, p i < p (i+1) ∧ apart f (p i) (p (i+1)) := by
  classical
  induction n generalizing a with
  | zero => exact ⟨fun _ => a,rfl,ab,by simp⟩
  | succ n ih =>
    have first (i : X) : ∃ c ∈ Set.Icc a b, ¬ (f i).hit c ∧
        ∀ t ∈ Set.Ico a c, (f i).hit t := by
      have ex : (Set.Icc a b ∩ {t | ¬ (f i).hit t}).Nonempty := by
        by_contra h'
        exact no ⟨{i},by simp,fun t ht => ⟨i,mem_singleton_self _,by_contra fun ne => h' ⟨t,ht,ne⟩⟩⟩
      have op : IsOpen {t | (f i).hit t} := by
        simp only [Row.hit,Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by unfold pred; fun_prop)
      obtain ⟨c,hc,min⟩ := (isCompact_Icc.inter_right op.isClosed_compl).exists_isMinOn ex continuousOn_id
      exact ⟨c,hc.1,hc.2,fun t ht => by_contra fun nt => ht.2.not_ge
        (min (show t ∈ Set.Icc a b ∩ {t | ¬ (f i).hit t} from ⟨⟨ht.1,ht.2.le.trans hc.1.2⟩,nt⟩))⟩
    choose c inside miss before using first
    obtain ⟨u,hu⟩ := h a ⟨le_rfl,ab⟩
    have left : (f u).hit a := fun z => (lt_add_of_pos_right _ he).trans_le (hu z)
    let J := univ.filter fun i => (f i).hit a
    obtain ⟨j,hj,mx⟩ := exists_max_image J c ⟨u,mem_filter.mpr ⟨mem_univ _,left⟩⟩
    have lt : a < c j := (inside j).1.lt_of_ne fun eq => miss j (eq ▸ (mem_filter.mp hj).2)
    have tail : ¬ Covered f (c j) b n := by
      rintro ⟨I,hi,ok⟩; apply no
      refine ⟨insert j I,(card_insert_le _ _).trans (Nat.succ_le_succ hi),fun t ht => ?_⟩
      rcases lt_or_ge t (c j) with r|r
      · exact ⟨j,mem_insert_self _ _,before j _ ⟨ht.1,r⟩⟩
      obtain ⟨i,hi',good⟩ := ok t ⟨r,ht.2⟩; exact ⟨i,mem_insert_of_mem hi',good⟩
    obtain ⟨p,p0,pn,step⟩ := ih (inside j).2 (fun x hx => h x ⟨lt.le.trans hx.1,hx.2⟩) tail
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => ℝ) i a p),rfl,pn,?_⟩
    rintro (_|i) hi
    · change a < p 0 ∧ apart f a (p 0); rw [p0]
      refine ⟨lt,fun i pair => ?_⟩
      have le := mx i (mem_filter.mpr ⟨mem_univ _,pair.1⟩)
      have bad := miss i; unfold Row.hit at bad; push Not at bad
      obtain ⟨k,hk⟩ := bad
      have h1 := pair.1 k; have h2 := pair.2 k
      have l := (inside i).1
      have inc : (f i).y < pred ((f i).ends k) (c i) := by
        unfold pred at *
        rcases le_total ((f i).ends k).1 ((f i).ends k).2 with s|s
        · nlinarith
        · nlinarith
      exact hk.not_gt inc
    · exact step i (by omega)

#print axioms packing
end
end ObjectiveTransport.Envelope
