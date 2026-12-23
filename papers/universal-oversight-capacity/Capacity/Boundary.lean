import Capacity.Recall

/-! # Limits, attainment, and the role of a strict subrate -/
noncomputable section
namespace Capacity
open Finset Filter
namespace ConcreteOversightGame
variable {G : ConcreteOversightGame} (π : G.Protocol)

theorem lifetime_limit (a : G.Agent) :
    Tendsto (fun n => risk π (G.truncate a n) [] G.start) atTop (nhds (catastropheProb π a)) :=
  tendsto_atTop_ciSup (increasing π a) ⟨1,by rintro _ ⟨n,rfl⟩; exact (risk_mem π _ _ _).2⟩

/-- A nonempty safe set guarantees an actual rate even under maximal repair cost. -/
theorem work_floor (n : ℕ) (h : G.Hist) (j : G.M) : -(n:ℝ) ≤ work π n h j := by
  induction n generalizing h j with
  | zero => simp
  | succ n ih =>
    rw [work_succ,Nat.cast_succ]
    apply Law.ge; intro o; apply Kernel.ge; rintro ⟨d,k⟩; apply Law.ge; intro z
    refine le_trans (b:=0+(-(n:ℝ)-1)) (by linarith) (add_le_add (Coin.lo _) ?_)
    apply Coin.ge
    · linarith [G.repair.hi,ih ((o,d,z,true)::h) k]
    · linarith [ih ((o,d,z,false)::h) k]

theorem nonempty_iff (G : ConcreteOversightGame) (δ : ℝ) :
    (G.rates δ).Nonempty ↔ ∃ p : G.Protocol, Safe p δ := by
  constructor
  · rintro ⟨_,p,hs,_⟩; exact ⟨p,hs⟩
  · rintro ⟨p,hs⟩; exact ⟨-1,p,hs,Eventually.of_forall fun t => by simpa [honestOutput] using work_floor p t [] G.start⟩

end ConcreteOversightGame
namespace Calendar
open ConcreteOversightGame
variable {ε : ℕ → Coin} {α β : Coin} {δ : ℝ} (π : Table)

/-- If a safe table earns the pointwise ceiling eventually, every entry was saturated. -/
theorem saturate (hd : δ < 1) (hs : Safe (G:=game ε α β) π δ)
    (hp : Productive (G:=game ε α β) π (net α (quota β δ))) (i : ℕ) :
    (freq π i).val = quota β δ := by
  obtain ⟨n,hn,hni⟩ := (hp.and (eventually_gt_atTop i)).exists
  change _ ≤ earnings ε α β π n [] at hn
  rw [ledger] at hn; simp only [List.length_nil,zero_add] at hn
  have he : ∑ j ∈ range n, net α (freq π j).val = ∑ _ ∈ range n, net α (quota β δ) := by
    apply le_antisymm (sum_le_sum fun j _ => net_mono _ (quota_bound π hd hs j)); simpa [mul_comm] using hn
  have ht := (sum_eq_sum_iff_of_le (s:=range n) (fun j _ => net_mono α (quota_bound π hd hs j))).mp he i (mem_range.mpr hni)
  exact mul_left_cancel₀ (by linarith [α.lo] : 1+α.val ≠ 0) (sub_left_inj.mp ht)

theorem probe (n : ℕ) (h : Tape) :
    exposure ε α β π (List.replicate n wait ++ [ambush,shoot]) h =
      let t := h.length+n
      let v := blind β (freq π (t+1)).val
      v + bill ε π t * (1-v) := by
  induction n generalizing h with
  | zero =>
    have eq (s : Tape) : risk (G:=game ε α β) π [shoot] s () = blind β (freq π s.length).val :=
      targeted π 0 s
    unfold exposure; rw [List.replicate_zero,List.nil_append,risk_cons]
    simp only [game,clock,Law.mean]; rw [table π]
    simp only [ambush,ite_true,ite_false,Bool.false_eq_true,Law.mean,eq,List.length_cons,add_zero,Coin.same]
    simp only [strike,Bool.not_true,ite_false,Bool.false_eq_true,bill,Coin.avg]; ring
  | succ n ih =>
    unfold exposure at *
    rw [List.replicate_succ,List.cons_append,risk_cons]
    simp only [game,clock,Law.mean]; rw [table π]
    simp only [Law.mean,wait,ite_true,Bool.false_eq_true,ite_false,
      ih,List.length_cons,add_assoc,add_comm 1,Coin.same]

theorem endpoint (hb : β.val < δ) (hd : δ < 1) :
    net α (quota β δ) ∈ (game ε α β).rates δ ↔ ∀ i, (ε i).val = 0 := by
  have he : blind β (quota β δ) = δ := by
    have hx : quota β δ * (1-β.val) = δ-β.val := div_mul_cancel₀ _ (sub_pos.mpr (hb.trans hd)).ne'
    unfold blind; linarith
  constructor
  · rintro ⟨p,hs,hp⟩ i
    have ht : exposure ε α β p (List.replicate i wait ++ [ambush,shoot]) [] ≤ δ :=
      (safe_iff (G:=game ε α β) p δ).mp hs _
    rw [probe] at ht; simp only [List.length_nil,zero_add,bill,saturate p hd hs hp,he] at ht
    by_contra hn
    have hq : 0 < quota β δ := div_pos (sub_pos.mpr hb) (sub_pos.mpr (hb.trans hd))
    linarith [mul_pos (mul_pos ((ε i).lo.lt_of_ne (Ne.symm hn)) hq) (sub_pos.mpr hd)]
  · intro h
    let q : Coin := ⟨_,(quota_coin hb.le hd).1,(quota_coin hb.le hd).2⟩
    refine ⟨release (fun _ => q),safe_budget _ (β.lo.trans hb.le) ?_ ?_,Eventually.of_forall fun n => ?_⟩
    · intro t; rw [freq_release]; exact he.le
    · intro n; simp [bill,h]
    · rw [output]; simp [net,q]; exact le_of_eq (by ring)

theorem open_boundary {a : Coin} (ha : 0 < a.val) (hb : β.val < δ) (hd : δ < 1) :
    (game (power a 2) α β).ExactCapacity δ = net α (quota β δ) ∧
    (game (power a 2) α β).ExactCapacity δ ∉ (game (power a 2) α β).rates δ := by
  rw [exact_summable ((power_summable ha 2).mpr (by decide)) hb.le hd,endpoint hb hd]
  exact ⟨rfl,fun h => ha.ne' (by simpa [power] using h 0)⟩

end Calendar
end Capacity
