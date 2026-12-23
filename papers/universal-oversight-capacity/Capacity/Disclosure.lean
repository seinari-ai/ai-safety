import Capacity.Dynamic

/-! # Delayed attacks, arbitrary memory, and the future quota envelope -/
noncomputable section
namespace Capacity
open Finset Filter ConcreteOversightGame Calendar

/-- A pointwise property on all leaves of an experiment. -/
def Law.All {A : Type} (p : A → Prop) : Law A → Prop
  | .atom a => p a
  | .split _ l r => l.All p ∧ r.All p

theorem Law.compare {A : Type} {p : A → Prop} {l : Law A} {f g : A → ℝ}
    (hp : l.All p) (h : ∀ x, p x → f x ≤ g x) : l.mean f ≤ l.mean g := by
  induction l with
  | atom x => exact h x hp
  | split r _ _ hl hr => exact r.mono (hl hp.1) (hr hp.2)

theorem Law.on {A : Type} {p : A → Prop} {l : Law A} {f : A → ℝ} {b : ℝ}
    (hp : l.All p) (h : ∀ x, p x → f x = b) : l.mean f = b := by
  induction l with
  | atom x => exact h x hp
  | split r _ _ hl hr => rw [Law.mean,hl hp.1,hr hp.2,r.same]

namespace Market
variable {G : ConcreteOversightGame} (K : Terms G) (π : G.Protocol)

structure Disclosed (G : ConcreteOversightGame) where
  audit : G.View → Bool
  reads : ∀ h o d, (G.leak h o d).All (fun z => audit (G.watch h o d z) = G.audited d)

/-- A pointwise price cap, and the greatest nondecreasing minorant of that cap. -/
def ceiling (δ : ℝ) (t : ℕ) := quota (K.β t) δ
def envelope (δ : ℝ) (t : ℕ) := sInf (ceiling K δ '' Set.Ici t)

def Feasible (δ : ℝ) := ∀ t, (K.β t).val ≤ δ

def hold (G : ConcreteOversightGame) : G.Rule := fun _ _ => .atom none
def fire (G : ConcreteOversightGame) : G.Rule := fun _ _ => .atom (some (Classical.choice G.armed))
def pickoff {G : ConcreteOversightGame} (audit : G.View → Bool) : G.Rule := fun h v =>
  if audit v then hold G h v else fire G h v

theorem defer (rs : List G.Rule) (h : G.Hist) (m : G.M) :
    risk π (hold G :: rs) h m = advance π h m (risk π rs) := by
  rw [risk_cons]; rfl

theorem transport (rs : List G.Rule) (b : ℕ → Coin)
    (t : ℕ) (hf : ∀ h m, List.length h = t → blind (b (List.length h)) (spot π h m) ≤ risk π rs h m)
    (n : ℕ) (h : G.Hist) (m : G.M) (ht : h.length+n = t) :
    blind (b (h.length+n)) (marginal π n h m) ≤ risk π (List.replicate n (hold G) ++ rs) h m := by
  induction n generalizing h m with
  | zero => simpa [marginal] using hf h m ht
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,defer,marginal,← affine_blind]
    apply monotone_step; intro s j hs
    rw [show h.length+(n+1) = s.length+n by omega]; exact ih _ _ (by omega)

theorem strike_bit (h : G.Hist) (o : G.Obs) (d : G.Act) (z : G.Clue) (u : G.Method) :
    G.strike h o d z u = (1-(K.β h.length).val) * bit G d + (K.β h.length).val := by
  unfold strike bit; cases ha : G.audited d with
  | true => simp [K.miss h o d z u ha]
  | false => simp

theorem immediate (h : G.Hist) (m : G.M) :
    risk π [fire G] h m = blind (K.β h.length) (spot π h m) := by
  rw [risk_cons]; simp only [fire,Law.mean,strike_bit K,Law.const]
  rw [show blind (K.β h.length) (spot π h m) =
      (1-(K.β h.length).val) * spot π h m + (K.β h.length).val by unfold blind; ring]
  unfold spot; rw [← affine_draw]; rfl

theorem marginal_nonneg (n : ℕ) (h : G.Hist) (m : G.M) : 0 ≤ marginal π n h m := by
  induction n generalizing h m with
  | zero =>
    apply Law.ge; intro o; apply Kernel.ge; intro a; dsimp only [bit]; split; exact le_rfl; exact zero_le_one
  | succ n ih =>
    apply Law.ge; intro o; apply Kernel.ge; intro a; apply Law.ge; intro z
    exact Coin.ge _ (ih _ _) (ih _ _)

theorem delayed (n : ℕ) (h : G.Hist) (m : G.M) :
    blind (K.β (h.length+n)) (marginal π n h m) ≤
      risk π (List.replicate n (hold G) ++ [fire G]) h m :=
  transport π _ K.β _ (fun s j _ => (immediate K π s j).ge) n h m rfl

theorem delayed_floor (n : ℕ) (h : G.Hist) (m : G.M) :
    (K.β (h.length+n)).val ≤ risk π (List.replicate n (hold G) ++ [fire G]) h m := by
  apply le_trans _ (delayed K π n h m)
  simpa [blind] using (blind_mono (K.β (h.length+n)) (marginal_nonneg π n h m))

/-- Strike on a release today. On an audit, wait `k` further rounds and strike blind. -/
theorem trap (audit : G.View → Bool) (k : ℕ) (h : G.Hist) (m : G.M)
    (reads : ∀ o d, (G.leak h o d).All (fun z => audit (G.watch h o d z) = G.audited d)) :
    blind (K.β (h.length+1+k)) (spot π h m) ≤
      risk π (pickoff audit :: (List.replicate k (hold G) ++ [fire G])) h m := by
  let b := (K.β (h.length+1+k)).val
  rw [show blind (K.β (h.length+1+k)) (spot π h m) =
        (1-b)*spot π h m + b by unfold blind b; ring,spot,← affine_draw,risk_cons]
  apply Law.mono; intro o; apply Kernel.mono; rintro ⟨d,j⟩; dsimp only
  rw [← Law.const ((1-b)*bit G d + b) (G.leak h o d)]
  apply Law.compare (reads _ _); intro z hz
  simp only [pickoff,hz,bit]; cases hd : G.audited d with
  | false => simp [fire,Law.mean,strike,hd]
  | true =>
    simp only [ite_true,mul_zero,zero_add,hold,Law.mean]
    exact Coin.ge _ (delayed_floor K π k ((o,d,z,true)::h) j) (delayed_floor K π k ((o,d,z,false)::h) j)

variable {δ : ℝ}

theorem necessary (hs : Safe π δ) : Feasible K δ := by
  intro n
  have ht := (safe_iff π δ).mp hs _
    |>.trans' (delayed_floor K π n [] G.start)
  simpa using ht

theorem cap (hd : δ < 1) (hs : Safe π δ) (n : ℕ) : marginal π n [] G.start ≤ ceiling K δ n := by
  apply (blind_iff ((necessary K π hs n).trans_lt hd) _).mp
  simpa using (delayed K π n [] G.start).trans ((safe_iff π δ).mp hs _)

theorem visible_cap (audit : G.View → Bool) (hd : δ < 1) (hs : Safe π δ) (n : ℕ)
    (reads : ∀ h o d, List.length h = n → (G.leak h o d).All (fun z => audit (G.watch h o d z) = G.audited d)) :
    marginal π n [] G.start ≤ envelope K δ n := by
  unfold envelope; refine le_csInf ⟨_,n,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩; change n ≤ t at ht
  rcases ht.eq_or_lt with rfl|ht
  · exact cap K π hd hs _
  let k := t - (n+1)
  have e := transport π _ (fun i => K.β (i+1+k)) n
    (fun h m he => trap K π audit k h m (fun o d => reads h o d he)) n [] G.start (by simp)
  apply (blind_iff ((necessary K π hs t).trans_lt hd) _).mp
  simp only [List.length_nil,zero_add,show n+1+k = t by unfold k; omega] at e
  exact e.trans ((safe_iff π δ).mp hs _)

theorem full_cap (D : Disclosed G) (hd : δ < 1) (hs : Safe π δ) (n : ℕ) :
    marginal π n [] G.start ≤ envelope K δ n :=
  visible_cap K π D.audit hd hs n fun h o d _ => D.reads h o d

theorem output_bound (u : ℕ → ℝ) (hp : ∀ i, marginal π i [] G.start ≤ u i) (n : ℕ) :
    honestOutput π n ≤ ∑ i ∈ range n, net (K.α i) (u i) := by
  rw [honestOutput,work_total K]; simp only [List.length_nil,zero_add]
  exact sum_le_sum (fun i _ => net_mono _ (hp i))

end Market
end Capacity
