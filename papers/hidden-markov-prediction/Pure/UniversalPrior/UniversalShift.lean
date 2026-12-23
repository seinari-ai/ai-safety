import Pure.UniversalPrior.PrefixPath
import Pure.UniversalPrior.RawEffective
import Pure.UniversalPrior.MuRandom

/-! Universality on an arbitrary cylinder, in the original mass units. -/
namespace UniversalPrior
open Primrec Atomless
open scoped Classical
variable {M : Word → ℝ}

private theorem oneBit (hu : Universal M) (b : Bool) : Universal (fun z => M (b::z)) := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  refine universal_iff.mpr ⟨⟨fun _ => hm.nonneg _,?_,fun x => hm.step (b::x)⟩,
    hl.pull (list_cons.comp (const b) .id),?_⟩
  · have st := hm.step []
    simp at st
    cases b <;> linarith [hm.nonneg [true],hm.nonneg [false],hm.root]
  intro S hs he
  let A := fun x : Word => x.head? ≠ some (!b)
  let T := fun x : Word => if A x then S x.tail else 0
  have ht : Lower T := by
    have re : REPred A := re_prim (Primrec.eq.comp list_head? (const (some (!b)))).not
    simpa only [T,show val (1,0) = 1 by simp [val],one_mul] using lower_on re (const (1,0)) list_tail he
  have ts : Semimeasure T := by
    refine ⟨fun x => ?_,by simpa [T,A] using hs.root,?_⟩
    · unfold T; split; exact hs.nonneg _; exact le_rfl
    rintro (_|⟨c,x⟩)
    · cases b <;> simp [T,A]
    · by_cases e : c = !b
      · simp [T,A,e]
      · simpa [T,A,e] using hs.step x
  obtain ⟨c,hc,h⟩ := hd T ts ht
  exact ⟨c,hc,fun x => by simpa [T,A] using h (b::x)⟩

theorem Universal.shift (hu : Universal M) (y : Word) : Universal (fun z => M (y++z)) := by
  induction y generalizing M with
  | nil => exact hu
  | cons b y ih => exact ih (oneBit hu b)

theorem raw_shift (M : Word → ℝ) (y : Word) (β : Weak.Path) (n : ℕ) :
    raw M (prepend y β) (y.length+n) = raw (fun z => M (y++z)) β n := by
  simp only [raw,Nat.add_assoc,pref_prepend]

theorem normalized_shift (M : Word → ℝ) (y : Word) (β : Weak.Path) (n : ℕ) :
    normalized M (prepend y β) (y.length+n) = normalized (fun z => M (y++z)) β n := by
  simp only [normalized,Nat.add_assoc,pref_prepend,List.append_assoc]

#print axioms Universal.shift
#print axioms raw_shift
#print axioms normalized_shift
end UniversalPrior
