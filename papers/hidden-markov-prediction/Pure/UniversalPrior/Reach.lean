import Pure.UniversalPrior.MuRandom

/-! Uniform reachability and lower envelopes. A certificate is a list of
proposed states and witnesses for the corresponding edges. Ignoring a failed
proposal leaves a reachable state; every finite path has a successful code.
No decidability, termination or finite branching hypothesis is needed. -/
namespace UniversalPrior
open Relation Primrec
variable {X : Type} {Edge : ℕ → X → X → Prop} {root : ℕ → X} {Mark : ℕ → X → Word → ℝ}

noncomputable def reachSup (Edge : ℕ → X → X → Prop) (root : ℕ → X)
    (Mark : ℕ → X → Word → ℝ) (i : ℕ) (x : Word) : ℝ :=
  sSup (insert 0 {r | ∃ s, ReflTransGen (Edge i) (root i) s ∧ r = Mark i s x})

theorem reachSup_lub (hb : ∀ i s, ReflTransGen (Edge i) (root i) s → ∀ x, Mark i s x ≤ 1)
    (i : ℕ) (x : Word) :
    IsLUB (insert 0 {r | ∃ s, ReflTransGen (Edge i) (root i) s ∧ r = Mark i s x})
      (reachSup Edge root Mark i x) := by
  refine isLUB_csSup ⟨0,.inl rfl⟩ ⟨1,?_⟩
  rintro _ (rfl | ⟨s,hs,rfl⟩)
  · exact zero_le_one
  · exact hb i s hs x

variable [Primcodable X]

theorem reachEnum (he : REPred (fun z : ℕ × X × X => Edge z.1 z.2.1 z.2.2))
    (hr : Primrec root) : ∃ f : ℕ × ℕ → X, Primrec f ∧
      ∀ i s, ReflTransGen (Edge i) (root i) s ↔ ∃ n, f (i,n) = s := by
  obtain ⟨b,hb,heq⟩ := re_iff_prim_witness.mp he
  let step (i : ℕ) (s : X) (z : X × ℕ) := if b ((i,s,z.1),z.2) then z.1 else s
  let l (n : ℕ) := (@Encodable.decode (List (X × ℕ)) _ n).getD []
  let f := fun z : ℕ × ℕ => (l z.2).foldl (step z.1) (root z.1)
  have hl : Primrec l := option_getD.comp Primrec.decode (const [])
  have hf : Primrec f := by
    have hs : Primrec (fun z : (ℕ × ℕ) × X × X × ℕ => z.2.1) := fst.comp snd
    have ht : Primrec (fun z : (ℕ × ℕ) × X × X × ℕ => z.2.2.1) := fst.comp (snd.comp snd)
    exact list_foldl (h := fun z p => step z.1 p.1 p.2) (hl.comp snd) (hr.comp fst)
      (Primrec.ite (Primrec.eq.comp (hb.comp (((fst.comp fst).pair (hs.pair ht)).pair
        (snd.comp (snd.comp snd)))) (const true)) ht hs)
  refine ⟨f,hf,fun i s => ?_⟩
  constructor
  · intro h
    induction h with
    | refl => exact ⟨Encodable.encode ([] : List (X × ℕ)), by simp [f,l]⟩
    | @tail s t h e ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨j,hj⟩ := (heq (i,s,t)).mp e
      refine ⟨Encodable.encode (l n ++ [(t,j)]),?_⟩
      change (l n).foldl (step i) (root i) = s at hn
      simp only [f,show l (Encodable.encode (l n ++ [(t,j)])) = l n ++ [(t,j)] by simp [l],
        List.foldl_append,hn,List.foldl_cons,List.foldl_nil,step,hj,if_true]
  · rintro ⟨n,rfl⟩
    change ReflTransGen (Edge i) (root i) ((l n).foldl (step i) (root i))
    generalize l n = L
    induction L using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton L z ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step]
      split
      · rename_i h
        exact ih.tail ((heq _).mpr ⟨_,h⟩)
      · exact ih

theorem lower_reachSup (he : REPred (fun z : ℕ × X × X => Edge z.1 z.2.1 z.2.2))
    (hr : Primrec root) (hm : Lower (fun z : ℕ × X × Word => Mark z.1 z.2.1 z.2.2))
    (hb : ∀ i s, ReflTransGen (Edge i) (root i) s → ∀ x, Mark i s x ≤ 1) :
    Lower (fun z : ℕ × Word => reachSup Edge root Mark z.1 z.2) := by
  obtain ⟨f,hf,hreach⟩ := reachEnum he hr
  obtain ⟨a,ha,hle,hgt⟩ := hm
  let g := fun z : (ℕ × Word) × ℕ => a ((z.1.1,f (z.1.1,z.2.unpair.1),z.1.2),z.2.unpair.2)
  have hg : Primrec g := by
    have hi : Primrec (fun z : (ℕ × Word) × ℕ => z.1.1) := fst.comp fst
    exact ha.comp ((hi.pair ((hf.comp (hi.pair (fst.comp (unpair.comp snd)))).pair
      (snd.comp fst))).pair (snd.comp (unpair.comp snd)))
  refine ⟨g,hg,?_,?_⟩
  · rintro ⟨i,x⟩ n
    exact (hle (i,f (i,n.unpair.1),x) n.unpair.2).trans
      ((reachSup_lub hb i x).1 (.inr ⟨_,(hreach i _).mpr ⟨_,rfl⟩,rfl⟩))
  · rintro ⟨i,x⟩ q hq
    obtain ⟨r,h,hqr⟩ := (lt_isLUB_iff (reachSup_lub hb i x)).mp hq
    rcases h with rfl | ⟨s,hs,rfl⟩
    · exact ⟨0,hqr.trans_le (val_nonneg _)⟩
    obtain ⟨n,rfl⟩ := (hreach i s).mp hs
    obtain ⟨j,hj⟩ := hgt (i,f (i,n),x) q hqr
    exact ⟨Nat.pair n j,by simpa only [g,Nat.unpair_pair] using hj⟩

#print axioms lower_reachSup
end UniversalPrior
