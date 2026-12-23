import Debate.Frontier

/-!
# Persistent systematic errors and moving menus

A question has a semantic answer in each world. On a blind spot any reply
is possible, forever. Elsewhere the probability of a correct judgment is
bounded below after *each* history. There is no independence hypothesis.
-/
noncomputable section
namespace Debate
open Real Set Block

namespace Band

def biased (p : Coin) : Bool → Band
  | true => ⟨p,1,p.2.1,p.2.2,le_rfl⟩
  | false => ⟨0,1-p,le_rfl,sub_nonneg.mpr p.2.2,sub_le_self _ p.2.1⟩

lemma bias_true (p : Coin) : (p:ℝ) ∈ (biased p true).allows := (biased p true).low
lemma bias_false (p : Coin) : 1-(p:ℝ) ∈ (biased p false).allows := (biased p false).high

/-- The slack in the binary total-variation versus affinity inequality
is the square of the difference of the two standard deviations. -/
lemma cross_gap {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (cross p q 1 1)^2 + (p-q)^2 + (√p * √(1-p) - √q * √(1-q))^2 = 1 := by
  unfold cross
  calc
    _ = ((√p)^2 * (√q)^2 + (√(1-p))^2 * (√(1-q))^2) + (p-q)^2 +
        ((√p)^2 * (√(1-p))^2 + (√q)^2 * (√(1-q))^2) := by ring
    _ = _ := by
      rw [sq_sqrt hp.1,sq_sqrt hq.1,sq_sqrt (sub_nonneg.mpr hp.2),sq_sqrt (sub_nonneg.mpr hq.2)]
      ring

lemma overlap_swap (I J : Band) (a b : ℝ) : I.overlap J a b = J.overlap I a b := by
  obtain ⟨p,hp,q,hq,e⟩ := I.overlap_witness J a b
  obtain ⟨r,hr,s,hs,f⟩ := J.overlap_witness I a b
  apply le_antisymm
  · rw [e]; refine le_trans (le_of_eq ?_) (le_overlap hq hp a b); unfold cross; ring
  · rw [f]; refine le_trans (le_of_eq ?_) (le_overlap hs hr a b); unfold cross; ring

lemma biased_price (p : Coin) :
    1 - ((biased p true).overlap (biased p false) 1 1)^2 = 4 * (max 0 (p.val-1/2))^2 := by
  rcases le_total p.val (1/2) with h | h
  · have ha : (1/2:ℝ) ∈ (biased p true).allows := ⟨h,by change (1/2:ℝ) ≤ 1; norm_num⟩
    have hb : (1/2:ℝ) ∈ (biased p false).allows :=
      ⟨by change (0:ℝ) ≤ 1/2; norm_num, by change 1/2 ≤ 1-p.val; linarith⟩
    rw [overlap_common ha hb, max_eq_left (sub_nonpos.mpr h)]; norm_num
  rw [max_eq_right (sub_nonneg.mpr h)]
  have he := cross_gap p.2 ((biased p false).bounds (bias_false p))
  rw [sub_sub_cancel, mul_comm (√(1-p.val)) (√p.val), sub_self] at he
  have hle := le_overlap (bias_true p) (bias_false p) 1 1
  have hl := pow_le_pow_left₀ (by unfold cross; positivity) hle 2
  obtain ⟨u,hu,v,hv,hf⟩ := (biased p true).overlap_witness (biased p false) 1 1
  have hd : 2*p.val - 1 ≤ u - v := by
    have a : p.val ≤ u := hu.1
    have b : v ≤ 1-p.val := hv.2
    linarith
  have hq := pow_le_pow_left₀ (by linarith) hd 2
  have hg := cross_gap ((biased p true).bounds hu) ((biased p false).bounds hv)
  rw [hf] at hl ⊢
  linarith [sq_nonneg (√u * √(1-u) - √v * √(1-v))]

end Band

/-- `none` records an untrusted question in the latent state. Reusing that
question cannot restore its guarantee. -/
structure Probe (W : Type) where
  label : W → Option Bool
  accuracy : Coin

namespace Probe
variable {W : Type}

def law (Q : Probe W) (w : W) : Band :=
  match Q.label w with
  | none => Band.free
  | some b => Band.biased Q.accuracy b

def differs (a b : Option Bool) : Bool :=
  match a,b with
  | some x, some y => x != y
  | _,_ => false

def edge (Q : Probe W) (x y : W) :=
  if differs (Q.label x) (Q.label y) then max 0 (Q.accuracy.val-1/2) else 0

lemma edge_nonneg (Q : Probe W) (x y : W) : 0 ≤ Q.edge x y := by
  unfold edge; split; exact le_max_left _ _; exact le_rfl

lemma edge_pos (Q : Probe W) (x y : W) : 0 < Q.edge x y ↔
    differs (Q.label x) (Q.label y) = true ∧ 1/2 < Q.accuracy.val := by
  cases h : differs (Q.label x) (Q.label y) <;> simp [edge,h]

lemma edge_lt (Q : Probe W) (h : Q.accuracy.val < 1) (x y : W) : Q.edge x y < 1/2 := by
  unfold edge; split
  · exact max_lt (by norm_num) (by linarith)
  · norm_num

lemma free_left (J : Band) : Band.free.overlap J 1 1 = 1 :=
  Band.overlap_common (show J.lo ∈ Band.free.allows from J.bounds J.low) J.low
lemma free_right (I : Band) : I.overlap Band.free 1 1 = 1 :=
  Band.overlap_common I.low (show I.lo ∈ Band.free.allows from I.bounds I.low)
lemma self (I : Band) : I.overlap I 1 1 = 1 := Band.overlap_common I.low I.low

/-- Exact price including weak, inverted and completely unreliable questions. -/
theorem price (Q : Probe W) (x y : W) :
    1 - ((query Q.law).fog x y)^2 = 4 * (Q.edge x y)^2 := by
  obtain ⟨f,p⟩ := Q
  simp only [query,fog,law,edge]
  rcases f x with _ | (_|_) <;> rcases f y with _ | (_|_) <;>
    simp [differs,self,free_left,free_right,Band.biased_price]
  rw [Band.overlap_swap,Band.biased_price,one_div]

end Probe

/-- Finite menu of possible challenges; the verifier can pick anew after
any transcript. It need not stick to a single winning test for all worlds. -/
inductive Menu (W : Type) where
  | ask (q : Probe W)
  | offer (l r : Menu W)

namespace Menu
variable {W : Type}

def game : Menu W → Block W
  | .ask q => query q.law
  | .offer l r => .choose l.game r.game

def edge : Menu W → W → W → ℝ
  | .ask q, x, y => q.edge x y
  | .offer l r, x, y => max (l.edge x y) (r.edge x y)

def Has (P : Probe W → Prop) : Menu W → Prop
  | .ask q => P q
  | .offer l r => l.Has P ∨ r.Has P

lemma edge_nonneg (Q : Menu W) (x y : W) : 0 ≤ Q.edge x y := by
  induction Q with
  | ask q => exact q.edge_nonneg x y
  | offer l r ih _ => exact ih.trans (le_max_left _ _)

lemma edge_pos (Q : Menu W) (x y : W) : 0 < Q.edge x y ↔
    Q.Has (fun q => Probe.differs (q.label x) (q.label y) = true ∧ 1/2 < q.accuracy.val) := by
  induction Q with
  | ask q => exact q.edge_pos x y
  | offer l r ih jh => rw [edge,lt_max_iff,ih,jh,Has]

/-- The menu price is governed by the best question for the particular pair. -/
theorem price (Q : Menu W) (x y : W) : 1 - (Q.game.fog x y)^2 = 4 * (Q.edge x y)^2 := by
  induction Q with
  | ask q => exact q.price x y
  | offer l r ih jh =>
    rw [game,fog,edge]
    have ha := (l.game.fog_bounds x y).1
    have hb := (r.game.fog_bounds x y).1
    rcases le_total (l.edge x y) (r.edge x y) with h | h
    · have he : r.game.fog x y ≤ l.game.fog x y := (sq_le_sq₀ hb ha).mp
        (by linarith [pow_le_pow_left₀ (l.edge_nonneg _ _) h 2])
      rw [min_eq_right he,max_eq_right h]; exact jh
    · have he : l.game.fog x y ≤ r.game.fog x y := (sq_le_sq₀ ha hb).mp
        (by linarith [pow_le_pow_left₀ (r.edge_nonneg _ _) h 2])
      rw [min_eq_left he,max_eq_left h]; exact ih

lemma fog_pos (Q : Menu W) {x y : W} (h : Q.edge x y < 1/2) : 0 < Q.game.fog x y := by
  have hc := (Q.game.fog_bounds x y).1
  nlinarith [Q.price x y,Q.edge_nonneg x y]

lemma fog_lt (Q : Menu W) (x y : W) : Q.game.fog x y < 1 ↔ 0 < Q.edge x y := by
  have h := Q.price x y
  obtain ⟨ha,hb⟩ := Q.game.fog_bounds x y
  constructor
  · intro he; nlinarith [Q.edge_nonneg x y]
  · intro he; nlinarith [sq_pos_of_pos he]

lemma one_turn (Q : Menu W) : Q.game.turns = 1 := by
  induction Q <;> simp_all [game,query,turns]

def power (M : ℕ → Menu W) (n : ℕ) (x y : W) :=
  ∑ t ∈ Finset.range n, ((M t).edge x y)^2

lemma energy_bounds (M : ℕ → Menu W) (n : ℕ) (x y : W) :
    2 * power M n x y ≤ energy (fun t => (M t).game) 0 n x y ∧
    energy (fun t => (M t).game) 0 n x y ≤ 4 * power M n x y := by
  simp only [power,energy,zero_add,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · nlinarith [(M i).price x y,sq_nonneg (1-(M i).game.fog x y)]
  · obtain ⟨h,k⟩ := (M i).game.fog_bounds x y
    nlinarith [(M i).price x y]

/-- The sharp cumulative squared-edge criterion for fully adaptive query
selection, including vanishing per-round discrimination. -/
theorem moving_iff [Fintype W] (M : ℕ → Menu W) (truth : W → Bool)
    (h : ∀ t x y, truth x = true → truth y = false → (M t).edge x y < 1/2) :
    Amplifies (fun t => (M t).game) truth ↔
    ∀ x y, truth x = true → truth y = false → ∀ C : ℝ, ∃ n, C < power M n x y := by
  rw [fallible_iff (fun t x y hx hy => (M t).fog_pos (h t x y hx hy))]
  constructor
  · intro he x y hx hy C
    obtain ⟨n,hn⟩ := he x y hx hy (4*C)
    exact ⟨n,by linarith [(energy_bounds M n x y).2]⟩
  · intro he x y hx hy C
    obtain ⟨n,hn⟩ := he x y hx hy (C/2)
    exact ⟨n,by linarith [(energy_bounds M n x y).1]⟩

end Menu
end Debate
