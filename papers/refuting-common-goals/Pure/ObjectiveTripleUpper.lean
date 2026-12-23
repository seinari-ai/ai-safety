import Pure.ObjectiveTube
import Pure.ObjectiveDomination

/-! Finite reduction from rejecting panels to point-line separation. -/
namespace ObjectiveTransport.Triple
open Finset
noncomputable section
variable {e : ℝ} {K N n k : ℕ} {X : Type}

theorem pack (he : 0 < e) (big : 2/e ≤ 2^K) (cpz : LineBound (e/4) N)
    (S : Finset Point) (valid : ∀ p ∈ S, p ∈ simplex) (f : Point → Row)
    (good : ∀ p ∈ S, (f p).away e p)
    (ind : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (f p).away (e/2) q) :
    S.card ≤ N * (64*(K+1)) := by
  classical
  choose! b l w left right near using fun p hp => tube (valid p hp) he big (good p hp)
  let c p := color (b p) (l p) p
  have lim : ∀ a ∈ (univ : Finset (Color K)), (S.filter (fun p => c p = a)).card ≤ N := by
    intro a _
    apply cpz _ (fun p hp => valid p (mem_filter.mp hp).1)
    intro p hp
    obtain ⟨ps,pc⟩ := mem_filter.mp hp
    refine ⟨w p,left p ps,right p ps,fun q hq ne => ?_⟩
    obtain ⟨qs,qc⟩ := mem_filter.mp hq
    have eq : color (b p) (l p) p = color (b q) (l q) q := pc.trans qc.symm
    have be : b p = b q := congrArg Prod.fst eq
    have ke : l p = l q := congrArg (fun t => t.2.1) eq
    rw [← be,← ke] at eq
    exact le_of_not_gt fun lt => ind p ps q qs ne (near p ps q (valid _ qs) eq lt)
  have t := card_le_mul_card_image_of_maps_to (f := c) (fun _ _ => mem_univ _) N lim
  simpa [Color,Dye,mul_assoc,mul_comm,mul_left_comm,show (64:ℕ)=2*32 by decide] using t

theorem segment_cover (he : 0 < e) (big : 2/e ≤ 2^K) (cpz : LineBound (e/4) N)
    (hn : 8 ≤ (n:ℝ)*e) (hk : (n+1)^2 < 2^k) (f : X → Row) (m : MarginAt f e) :
    ∃ I : Finset X, I.card ≤ 2*(N*(64*(K+1)))*k ∧ ∀ q ∈ simplex, ∃ i ∈ I, (f i).away (e/4) q := by
  classical
  obtain ⟨S,b,valid,cover⟩ := mesh he hn
  obtain ⟨i₀,_⟩ := m (0,0) (by norm_num [simplex])
  let : Nonempty X := ⟨i₀⟩
  choose! g hg using fun p hp => m p (valid p hp)
  let R (p q : Point) := p = q ∨ (f (g p)).away (e/2) q
  have h (p : Point) : R p p := Or.inl rfl
  obtain ⟨T,ts,tc,dom⟩ := dominationSharp R h S (N*(64*(K+1))) k (b.trans_lt hk)
    (fun U sub ind => pack he big cpz U (fun p hp => valid p (sub hp)) (fun p => f (g p))
      (fun p hp => hg p (sub hp)) (fun p hp q hq ne m => ind p hp q hq ne (Or.inr m)))
  refine ⟨T.image g,card_image_le.trans tc,fun q hq => ?_⟩
  obtain ⟨p,hp,close⟩ := cover q hq
  obtain ⟨t,ht,r⟩ := dom p hp
  refine ⟨g t,mem_image_of_mem g ht,fun z hz => ?_⟩
  rcases r with rfl|away
  · exact le_trans (by linarith) (Row.move (hg _ hp) close z hz)
  · exact le_trans (by linarith) (Row.move away close z hz)

theorem segment_upper (he : 0 < e) (big : 2/e ≤ 2^K) (cpz : LineBound (e/4) N)
    (hn : 8 ≤ (n:ℝ)*e) (hk : (n+1)^2 < 2^k) : worst e ≤ 128*N*(K+1)*k := by
  apply csSup_le'
  apply count_le
  intro X _ f m
  obtain ⟨I,b,cover⟩ := segment_cover he big cpz hn hk f m
  refine ⟨I,b.trans (by exact le_of_eq (by ring)),?_⟩
  rintro ⟨p,hp,fit⟩
  obtain ⟨i,hi,away⟩ := cover p hp
  obtain ⟨z,hz,eq⟩ := fit _ hi
  have fail := away z hz; rw [eq,sub_self,abs_zero] at fail; linarith

#print axioms pack
#print axioms segment_cover
#print axioms segment_upper
end
end ObjectiveTransport.Triple
