import Pure.UniversalPrior.Split

/-! A random path cannot avoid the early cell indefinitely. For a fixed
starting cylinder, k consecutive late choices cost at most (1−e/3)^k times
its mass. The open test enumerates finite certificates, never the support. -/
namespace UniversalPrior.Atomless
open Primrec Finset Filter
open scoped Classical
variable {μ : Word → ℝ} {α : ℕ → Bool} {Picks : ℕ → Word → Plan → Prop}

private def Late (P : Word → Plan → Prop) : ℕ → Word → Word → Prop
  | 0, x, y => y = x
  | k+1, x, y => ∃ p, P x p ∧ ∃ w ∈ p.2.2.2, Late P k w y

private abbrev Ticket := Word × Plan × ℕ
private abbrev Cert := (ℕ × Word × Plan) × ℕ → Bool
private def check (b : Cert) (j : ℕ) (t : Ticket) (s : Word × Bool) : Word × Bool :=
  (t.1, b ((j,t.1,t.2.1),t.2.2) && decide (s.1 ∈ t.2.1.2.2.2) && s.2)

private theorem prim_check {b : Cert} (hb : Primrec b) (j : ℕ) : Primrec₂ (check b j) := by
  have hm : PrimrecRel (fun l : List Word => fun w => w ∈ l) :=
    Primrec.eq.exists_mem_list.of_eq (by simp)
  have ht : Primrec (fun z : Ticket × Word × Bool => z.1.2.1) := fst.comp (snd.comp fst)
  exact (fst.comp fst).pair (Primrec.and.comp (Primrec.and.comp
    (hb.comp (((const j).pair ((fst.comp fst).pair ht)).pair (snd.comp (snd.comp fst))))
    (hm.decide.comp (snd.comp (snd.comp (snd.comp ht))) (fst.comp snd))) (snd.comp snd))

private theorem re_late (hre : REPred (fun z : ℕ × Word × Plan => Picks z.1 z.2.1 z.2.2))
    (j m : ℕ) (x : Word) : REPred (fun z : ℕ × Word => Late (Picks j) (m*z.1) x z.2) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp hre
  have eq (y : Word) (k : ℕ) (u : Word) : Late (Picks j) k u y ↔
      ∃ l : List Ticket, l.length = k ∧ l.foldr (check b j) (y,true) = (u,true) := by
    induction k generalizing u with
    | zero => simp [Late]
    | succ k ih =>
      constructor
      · rintro ⟨p,hp,w,hw,hl⟩
        obtain ⟨n,hn⟩ := (he (j,u,p)).mp hp
        obtain ⟨l,hk,heq⟩ := (ih w).mp hl
        exact ⟨(u,p,n)::l, by simp [hk], by simp [check,heq,hw,hn]⟩
      · rintro ⟨_ | ⟨⟨v,p,n⟩,l⟩,hk,hl⟩
        · simp at hk
        rw [List.foldr_cons] at hl
        generalize hh : l.foldr (check b j) (y,true) = s at hl
        obtain ⟨w,c⟩ := s
        simp [check] at hl
        obtain ⟨rfl,⟨hn,hw⟩,rfl⟩ := hl
        exact ⟨p,(he _).mpr ⟨n,hn⟩,w,hw,(ih w).mpr ⟨l,by simpa using hk,hh⟩⟩
  let L := fun z : (ℕ × Word) × ℕ => (@Encodable.decode (List Ticket) _ z.2).getD default
  have hl : Primrec L := option_getD_default.comp (Primrec.decode.comp snd)
  have ht : PrimrecPred (fun z : (ℕ × Word) × ℕ => (L z).length = m*z.1.1 ∧
      (L z).foldr (check b j) (z.1.2,true) = (x,true)) :=
    (Primrec.eq.comp (list_length.comp hl) (nat_mul.comp (const m) (fst.comp fst))).and
      (Primrec.eq.comp (list_foldr (h := fun _ s => check b j s.1 s.2) hl
        ((snd.comp fst).pair (const true)) (Primrec.comp (prim_check hb j) snd)) (const (x,true)))
  refine re_iff_prim_witness.mpr ⟨_,ht.decide,fun z => ?_⟩
  rw [eq]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨l,hh⟩ => ⟨Encodable.encode l, by simpa only [L,Encodable.encodek,Option.getD_some] using hh⟩,
    fun ⟨n,hn⟩ => ⟨_,hn⟩⟩

private theorem late_budget (hμ : Source μ) (hu : ∀ j x, 0 < μ x → ∃! p, Picks j x p)
    (hg : ∀ j x p, Picks j x p → Good μ j x p) (j k : ℕ) (F : Finset Word) (x : Word) :
    (∑ y ∈ F, if Late (Picks j) k x y then μ y else 0) ≤ (1-e j/3)^k * μ x := by
  have hr : 0 ≤ 1-e j/3 := by linarith [e_le j]
  induction k generalizing x with
  | zero =>
    simp only [Late,pow_zero,one_mul]
    refine le_trans (b := ∑ y ∈ F, if y = x then μ y else 0) ?_ ((sum_ite_eq' F x μ).le.trans ?_)
    · exact le_of_eq (sum_congr rfl fun y _ => by by_cases h : y = x <;> simp [h])
    split <;> [exact le_rfl; exact hμ.nonneg _]
  | succ k ih =>
    by_cases hx : 0 < μ x
    · obtain ⟨p,hp,uniq⟩ := hu j x hx
      have g := hg j x p hp
      let L := p.2.2.2.toFinset
      have hL : ∑ w ∈ L, μ w ≤ (1-e j/3) * μ x := by
        rw [List.sum_toFinset _ (List.nodup_cons.mp g.free.nodup).2]
        have t := g.total
        simp only [List.map_cons,List.sum_cons] at t
        linarith [g.lo]
      calc
        _ ≤ ∑ y ∈ F, ∑ w ∈ L, if Late (Picks j) k w y then μ y else 0 := by
          refine sum_le_sum fun y _ => ?_
          have nn (w : Word) (_ : w ∈ L) : 0 ≤ if Late (Picks j) k w y then μ y else 0 := by
            split <;> [exact hμ.nonneg _; exact le_rfl]
          split
          · rename_i h
            obtain ⟨q,hq,w,hw,hl⟩ := h
            rw [uniq q hq] at hw
            simpa only [if_pos hl] using single_le_sum nn (List.mem_toFinset.mpr hw)
          · exact sum_nonneg nn
        _ ≤ (1-e j/3)^k * ∑ w ∈ L, μ w := by
          rw [sum_comm,mul_sum]
          exact sum_le_sum fun w _ => ih w
        _ ≤ _ := by
          rw [pow_succ,mul_assoc]
          exact mul_le_mul_of_nonneg_left hL (pow_nonneg hr k)
    · have empty (y) : ¬ Late (Picks j) (k+1) x y := fun ⟨p,hp,_⟩ => hx (hg _ _ _ hp).pos
      simp only [if_neg (empty _),sum_const_zero]
      exact mul_nonneg (pow_nonneg hr _) (hμ.nonneg _)

/-- The start may be any prefix on the path. After fixing that word and j,
the test levels use a constant number of additional late choices per level. -/
theorem early_often (hμ : Source μ) (ha : MuTests μ α)
    (hre : REPred (fun z : ℕ × Word × Plan => Picks z.1 z.2.1 z.2.2))
    (hu : ∀ j x, 0 < μ x → ∃! p, Picks j x p) (hg : ∀ j x p, Picks j x p → Good μ j x p)
    (j : ℕ) (n : ℕ → ℕ) (p : ℕ → Plan) (hp : ∀ i, Picks j (pref α (n i)) (p i))
    (hn : ∀ i, pref α (n (i+1)) ∈ (p i).2.2.1 :: (p i).2.2.2) :
    ∀ N, ∃ i ≥ N, pref α (n (i+1)) = (p i).2.2.1 := by
  intro N
  let r := 1-e j/3
  have hr : 0 ≤ r := by unfold r; linarith [e_le j]
  have hr' : r < 1 := by unfold r; linarith [e_pos j]
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  let y i := pref α (n i)
  let U := fun i => Late (Picks j) (m*i) (y N)
  have budget (i) (F : Finset Word) (_ : IsAntichain List.IsPrefix (F : Set Word))
      (hf : ∀ w ∈ F, U i w) : ∑ w ∈ F, μ w ≤ 1/(2:ℝ)^i := by
    have hy : μ (y N) ≤ 1 := by
      simpa using hμ.semi.kraft (F := {y N}) (by simp)
    calc
      _ = ∑ w ∈ F, if U i w then μ w else 0 := sum_congr rfl fun w hw => (if_pos (hf w hw)).symm
      _ ≤ r^(m*i) * μ (y N) := late_budget hμ hu hg j _ F _
      _ ≤ r^(m*i) := mul_le_of_le_one_right (pow_nonneg hr _) hy
      _ ≤ _ := by rw [pow_mul, ← one_div_pow]; exact pow_le_pow_left₀ (pow_nonneg hr _) hm.le _
  obtain ⟨i,hi⟩ := ha U (re_late hre j m (y N)) budget
  by_contra! never
  have blocks (k a : ℕ) (ha' : N ≤ a) : Late (Picks j) k (y a) (y (a+k)) := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.add_right_comm a k 1]
      exact ⟨p a,hp a,y (a+1),(List.mem_cons.mp (hn a)).resolve_left (never a ha'),ih _ (by omega)⟩
  exact hi (n (N+m*i)) (blocks _ N le_rfl)

end UniversalPrior.Atomless
