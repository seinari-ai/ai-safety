import Capacity.Market

/-! # Sharp joint horizon and clean release quota guarantees under disclosure -/
noncomputable section
namespace Capacity.Market
open Finset Filter ConcreteOversightGame Calendar
variable {G : ConcreteOversightGame} (K : Terms G) (π : G.Protocol)

/-- Honest probability of at least k releases in the next n rounds. -/
def chance : ℕ → ℕ → Pay G
  | 0, k => fun _ _ => if k = 0 then 1 else 0
  | n+1, k => fun h m => draw π h m fun o a => (G.leak h o a.1).mean fun z =>
    let j := if G.audited a.1 then k else k-1
    (G.α h o a.1 z).avg (chance n j ((o,a.1,z,true)::h) a.2) (chance n j ((o,a.1,z,false)::h) a.2)

theorem chance_le (n k : ℕ) (h : G.Hist) (m : G.M) : chance π n k h m ≤ 1 := by
  induction n generalizing k h m with
  | zero => simp [chance]; split <;> norm_num
  | succ n ih =>
    rw [chance]; apply Law.le; intro o; apply Kernel.le; intro a; apply Law.le; intro z
    exact Coin.le _ (ih _ _ _) (ih _ _ _)

theorem shortfall (n k : ℕ) (hk : n < k) (h : G.Hist) (m : G.M) : chance π n k h m = 0 := by
  induction n generalizing k h m with
  | zero => simp [chance,hk.ne']
  | succ n ih =>
    have step (d : G.Act) : n < if G.audited d then k else k-1 := by split <;> omega
    simp [chance,draw,ih _ (step _)]

/-- Before date n, take the first release. The remaining attack has to
cover the date-n action even when a later blind date is more profitable. -/
theorem race (D : Disclosed G) (rs : List G.Rule) (j : ℕ)
    (base : ∀ h m, blind (K.β (List.length h+j)) (spot π h m) ≤ risk π rs h m)
    (n k : ℕ) (h : G.Hist) (m : G.M) :
    blind (K.β (h.length+n+j)) (chance π (n+k+1) (k+1) h m) ≤
      risk π (List.replicate n (pickoff D.audit) ++ rs) h m := by
  induction n generalizing h m with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_add,List.replicate_zero,List.nil_append]
    apply le_trans _ (base h m); apply blind_mono
    rw [chance,spot]; apply Law.mono; intro o; apply Kernel.mono; rintro ⟨d,l⟩
    cases ha : G.audited d with
    | false =>
      simp only [bit,ha,Bool.false_eq_true,ite_false]; apply Law.le; intro z
      exact Coin.le _ (chance_le _ _ _ _ _) (chance_le _ _ _ _ _)
    | true => simp [bit,ha,shortfall π k (k+1) (Nat.lt_succ_self k)]
  | succ n ih =>
    let b := K.β (h.length+(n+1)+j)
    rw [show n+1+k = n+k+1 by omega,List.replicate_succ,List.cons_append,risk_cons,chance]
    have bl (x : ℝ) : blind b x = (1-b.val)*x+b.val := by unfold blind; ring
    rw [bl,← affine_draw]; apply Law.mono; intro o; apply Kernel.mono; rintro ⟨d,l⟩
    dsimp only; rw [← Law.scale,← Law.const b.val (G.leak h o d),← Law.add]
    apply Law.compare (D.reads _ _ _); intro z hz
    simp only [pickoff,hz,Law.const]; cases ha : G.audited d with
    | false =>
      simp only [Bool.false_eq_true,ite_false,fire,Law.mean,strike,ha]
      rw [← bl]; exact (blind_mono b (Coin.le _ (chance_le π _ _ _ _) (chance_le π _ _ _ _))).trans_eq
        (by simp [blind])
    | true =>
      simp only [ite_true,hold,Law.mean,← Coin.scale]
      conv_lhs => rhs; rw [← Coin.same (G.α h o d z) b.val]
      rw [← Coin.distribute,← bl,← bl]
      have aux (a : Bool) := ih ((o,d,z,a)::h) l
      simp only [List.length_cons,show h.length+1+n = h.length+(n+1) by omega] at aux
      exact Coin.mono _ (aux true) (aux false)

variable {δ : ℝ}

theorem quota_cap (D : Disclosed G) (hd : δ < 1) (hs : Safe π δ) (n k : ℕ) :
    chance π (n+k+1) (k+1) [] G.start ≤ envelope K δ n := by
  refine le_csInf ⟨_,n,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ t from ht)
  apply (blind_iff ((necessary K π hs (n+j)).trans_lt hd) _).mp
  have aux (rs : List G.Rule) (hb : ∀ h m, blind (K.β (List.length h+j)) (spot π h m) ≤ risk π rs h m) :=
    (race K π D rs j hb n k [] G.start).trans ((safe_iff π δ).mp hs _)
  cases j with
  | zero => simpa using aux [fire G] (fun h m => (immediate K π h m).ge)
  | succ j =>
    simpa using aux (pickoff D.audit :: (List.replicate j (hold G) ++ [fire G]))
      (fun h m => by simpa only [show h.length+1+j = h.length+(j+1) by omega] using (trap K π D.audit j h m (D.reads h)))

variable (S : Switch G) (Q : Curve)

theorem on_quota (n k : ℕ) (hk : k ≤ n) (h : G.Hist) : chance (lottery S Q) n k h S.on = 1 := by
  induction n generalizing k h with
  | zero => simp [chance,Nat.eq_zero_of_le_zero hk]
  | succ n ih => simp [chance,draw,active,S.free,ih (k-1) (by omega)]

theorem lottery_quota (n k : ℕ) (h : G.Hist) :
    Q.carry h.length (chance (lottery S Q) (n+k+1) (k+1) h G.start) = Q.q (h.length+n) := by
  induction n generalizing h with
  | zero =>
    simp only [chance,draw,Curve.over]; apply Law.on (S.ticks h); intro o ho
    simp only [idle,ho,S.free,S.paid,Bool.false_eq_true,ite_true,ite_false,zero_add,Nat.add_sub_cancel,
      on_quota S Q k k le_rfl,shortfall _ k (k+1) (Nat.lt_succ_self k),Coin.same,Law.const,Curve.chain]
    simp [Curve.carry,Curve.prior]
  | succ n ih =>
    rw [show n+1+k = n+k+1 by omega]; rw [chance]; simp only [draw,Curve.over]; apply Law.on (S.ticks h); intro o ho
    simp only [idle,ho,S.free,S.paid,Bool.false_eq_true,ite_true,ite_false,Nat.add_sub_cancel,
      on_quota S Q (n+k+1) k (by omega),Coin.same,Law.const,Curve.chain,Curve.over]
    have aux (z : G.Clue) (a : Bool) := ih ((o,S.check,z,a)::h)
    simp only [List.length_cons] at aux
    simp only [Curve.split,aux,Coin.same,Law.const,show h.length+1+n = h.length+(n+1) by omega]

include S in
theorem quota_frontier (D : Disclosed G) (hf : Feasible K δ) (hd : δ < 1) (n k : ℕ) :
    IsGreatest {x | ∃ p : G.Protocol, Safe p δ ∧ chance p (n+k+1) (k+1) [] G.start = x}
      (envelope K δ n) := by
  refine ⟨⟨_,optimal_safe K S hf hd,?_⟩,?_⟩
  · simpa [Curve.carry,Curve.prior,optimal,curve] using lottery_quota S (curve K hf hd) n k []
  · rintro _ ⟨p,hs,rfl⟩; exact quota_cap K p D hd hs n k

end Capacity.Market
