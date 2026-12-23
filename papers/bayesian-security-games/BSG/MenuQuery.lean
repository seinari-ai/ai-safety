module

public import BSG.Grid
public import BSG.ProfilePoly

/-! A menu evaluation constructs an explicit auction and reads the clearing
assignment. The deviations and probes use the same prices as the proof. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796» Groundwork

namespace MenuQuery

def offer (g : GameInput) (A : ℚ) (i j : ℕ) (y : ℚ) :=
  (-(Profile.pay g i j).1) + (Profile.slope g i j + A⁻¹) * y

def here (g : GameInput) (A t : ℚ) (q : MatrixQ) (j : ℕ) :=
  price A t (Profile.benefit g j) (load g.numTypes q j)

def menuBids (g : GameInput) (A t : ℚ) (ys : List ℚ) : List Bid :=
  (Profile.types g).flatMap fun i => (Profile.targets g).flatMap fun j =>
    ys.map fun y => (i, j, offer g A i j y, quota A t (Profile.benefit g j) y)

def instanceOf (g : GameInput) (A t : ℚ) (ys : List ℚ) : AuctionInput :=
  (g.2.2.map Prod.fst, g.2.1.map fun _ => (), menuBids g A t ys)

def test (g : GameInput) (A t : ℚ) (q : MatrixQ) (e : ℚ) : Bool :=
  (Profile.types g).all fun i => (Profile.targets g).all fun j => (Profile.targets g).all fun k =>
    decide (entry q i j ≤ 0) ||
      decide (offer g A i j (here g A t q j) ≤ offer g A i k (here g A t q k) + e)

def trial (auction : AuctionInput → MatrixQ) (g : GameInput) (A t : ℚ) (N : ℕ) (M : Menu) :=
  auction (instanceOf g A t (levels N M))

def query (auction : AuctionInput → MatrixQ) (g : GameInput) (A t : ℚ) (N : ℕ) (e : ℚ) (M : Menu) :=
  let q := trial auction g A t N M
  (test g A t q e, probes g A t N q)

@[simp] theorem offer_fin (g : GameInput) (A : ℚ) (i : Fin g.numTypes) (j : Fin g.numTargets)
    (y : ℚ) : offer g A i j y = ask g A i j y := by
  simp only [offer, Profile.slope, Profile.pay_fin, ask, slope, diff]

@[simp] theorem here_fin (g : GameInput) (A t : ℚ) (q : MatrixQ) (j : Fin g.numTargets) :
    here g A t q j = quote g A t q j := by
  rw [here, Profile.benefit_fin]

variable {g : GameInput} {A t e : ℚ} {q : MatrixQ} {ys : List ℚ} {N : ℕ}

private theorem bid_mem (b : Bid) : b ∈ menuBids g A t ys ↔
    ∃ (i : Fin g.numTypes) (j : Fin g.numTargets) (y : ℚ), y ∈ ys ∧
      (i.val, j.val, ask g A i j y, quota A t (gain g j) y) = b := by
  simp only [menuBids, Profile.types, Profile.targets, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,y,hy,eq⟩
    refine ⟨⟨i,hi⟩,⟨j,hj⟩,y,hy,?_⟩
    rwa [← offer_fin, ← Profile.benefit_fin]
  · rintro ⟨i,j,y,hy,eq⟩
    exact ⟨i,i.isLt,j,j.isLt,y,hy,by rwa [offer_fin, Profile.benefit_fin]⟩

private theorem list_get (l : List ℚ) (i : Fin l.length) : l.get i = l[i.val]?.getD 0 := by
  rw [List.getElem?_eq_getElem i.isLt]; rfl

theorem instance_valid (H : Tame g A) (hy : 2 ∈ ys) (t : ℚ) :
    AuctionValid (instanceOf g A t ys) := by
  dsimp only [AuctionValid, instanceOf]
  simp only [list_get]
  rw [List.length_map, List.length_map]
  have pri (i : Fin g.numTypes) : (g.2.2.map Prod.fst)[i.val]?.getD 0 = g.prior i := by
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl
  refine ⟨fun i => (pri i).symm ▸ (H.valid.2.2.2.2 i).1, ?_, ?_, ?_⟩
  · exact (Finset.sum_congr rfl fun i _ => pri i).trans H.valid.2.2.1
  · intro b hb
    obtain ⟨i,j,y,_,rfl⟩ := (bid_mem b).mp hb
    exact ⟨i.isLt,j.isLt,le_max_left _ _⟩
  · intro i
    let j : Fin g.numTargets := ⟨0, H.valid.1⟩
    exact ⟨_, (bid_mem _).mpr ⟨i,j,2,hy,rfl⟩, rfl, H.price_full t _ (H.gain_nonneg j)⟩

theorem posted_of_clears (H : Tame g A) (h : Clears (instanceOf g A t ys) q) :
    Assignment g q ∧ Posted g A t q ys := by
  dsimp only [Clears, instanceOf] at h
  simp only [list_get] at h
  rw [List.length_map, List.length_map] at h
  have a : Assignment g q := by
    refine ⟨h.1,fun i => (h.2.1 i).trans ?_⟩
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl
  refine ⟨a,?_⟩
  intro i j k hp y hy hlt
  obtain ⟨b,hb,hi,hj,hl,ha⟩ := h.2.2 i j hp
  obtain ⟨i',j',z,_,rfl⟩ := (bid_mem _).mp hb
  have hi' : i' = i := Fin.ext hi
  have hj' : j' = j := Fin.ext hj
  subst i'; subst j'
  have hpos : 0 < mass g q j := hp.trans_le (Finset.single_le_sum
    (f := fun u : Fin g.numTypes => entry q u j) (fun u _ => a.nonneg u j) (Finset.mem_univ i))
  have hz : quote g A t q j ≤ z := (price_le_quota H.pos (H.gain_nonneg j) hpos).mpr hl
  exact (H.ask_mono i j hz).trans
    (ha _ ((bid_mem _).mpr ⟨i,k,y,hy,rfl⟩) rfl
      ((price_lt_quota H.pos (H.gain_nonneg k) (a.mass_nonneg k)).mp hlt))

theorem run {auction : AuctionInput → MatrixQ} (ha : AuctionSolver auction)
    (H : Tame g A) (t : ℚ) (N : ℕ) (M : Menu) :
    Assignment g (trial auction g A t N M) ∧ Posted g A t (trial auction g A t N M) (levels N M) :=
  posted_of_clears H (ha.2 _ (instance_valid H List.mem_cons_self t))

theorem test_iff : test g A t q e = true ↔ Responds g A t q e := by
  simp only [test, Profile.targets, Profile.types, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h i j k hp
    have hh := (h i i.isLt j j.isLt k k.isLt).resolve_left hp.not_ge
    simpa only [offer_fin, here_fin] using hh
  · intro h i hi j hj k hk
    by_cases hp : entry q i j ≤ 0
    · exact .inl hp
    right
    have hh := h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (lt_of_not_ge hp)
    rwa [← offer_fin, ← offer_fin, ← here_fin, ← here_fin] at hh

section Machine
variable {α : Type} [Enc α] {G : α → GameInput} {a b y : α → ℚ} {u v n : α → ℕ}
    {Q : α → MatrixQ} {Y : α → List ℚ} {M : α → Menu} {auction : AuctionInput → MatrixQ}

@[fun_prop] theorem poly_offer (hg : PolyT G) (ha : PolyT a) (hi : PolyT u) (hj : PolyT v)
    (hy : PolyT y) : PolyT fun p => offer (G p) (a p) (u p) (v p) (y p) := by
  unfold offer Profile.slope; fun_prop

@[fun_prop] theorem poly_benefit (hg : PolyT G) (hj : PolyT v) :
    PolyT fun p => Profile.benefit (G p) (v p) := by unfold Profile.benefit; fun_prop

theorem ofFn_range {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem <;> simp

@[fun_prop] theorem poly_load (hg : PolyT G) (hq : PolyT Q) (hj : PolyT v) :
    PolyT fun p => load (G p).numTypes (Q p) (v p) := by
  have h : PolyT fun p => ((Profile.types (G p)).map fun i => entry (Q p) i (v p)).sum := by
    fun_prop
  exact h.congr fun p => by rw [Profile.types, ofFn_range, List.sum_ofFn]; rfl

@[fun_prop] theorem poly_here (hg : PolyT G) (ha : PolyT a) (hb : PolyT b) (hq : PolyT Q)
    (hj : PolyT v) : PolyT fun p => here (G p) (a p) (b p) (Q p) (v p) := by
  unfold here price coverage clip; fun_prop

@[fun_prop] theorem poly_instance (hg : PolyT G) (ha : PolyT a) (hb : PolyT b) (hy : PolyT Y) :
    PolyT fun p => instanceOf (G p) (a p) (b p) (Y p) := by
  unfold instanceOf menuBids quota; fun_prop

@[fun_prop] theorem poly_test (hg : PolyT G) (ha : PolyT a) (hb : PolyT b) (hq : PolyT Q)
    (he : PolyT y) : PolyT fun p => test (G p) (a p) (b p) (Q p) (y p) := by
  unfold test
  apply PolyT.all _ (by fun_prop)
  apply PolyT.all _ (by fun_prop)
  apply PolyT.all _ (by fun_prop)
  exact PolyT.or' (PolyT.decide_leQ (by fun_prop) (PolyT.const 0))
    (PolyT.decide_leQ (by fun_prop) (by fun_prop))

@[fun_prop] theorem poly_probes (hg : PolyT G) (ha : PolyT a) (hb : PolyT b) (hn : PolyT n)
    (hq : PolyT Q) : PolyT fun p => probes (G p) (a p) (b p) (n p) (Q p) := by
  have h : PolyT fun p => (Profile.targets (G p)).map fun j => idx (n p) (here (G p) (a p) (b p) (Q p) j) := by
    unfold idx; fun_prop
  exact h.congr fun p => by simp only [Profile.targets, ofFn_range, here_fin, probes]

theorem poly_trial (h : PolyT auction) (hg : PolyT G) (ha : PolyT a) (hb : PolyT b)
    (hn : PolyT n) (hm : PolyT M) :
    PolyT fun p => trial auction (G p) (a p) (b p) (n p) (M p) := by
  unfold trial levels; exact h.comp (by fun_prop)

theorem poly_query (h : PolyT auction) (hg : PolyT G) (ha : PolyT a) (hb : PolyT b)
    (hn : PolyT n) (he : PolyT y) (hm : PolyT M) :
    PolyT fun p => query auction (G p) (a p) (b p) (n p) (y p) (M p) := by
  have ht := poly_trial h hg ha hb hn hm
  exact (poly_test hg ha hb ht he).prodMk (poly_probes hg ha hb hn ht)

end Machine
end MenuQuery
end BSG
