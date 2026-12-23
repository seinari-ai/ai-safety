import Pure.UniversalPrior.SchnorrReplay
import Pure.UniversalPrior.SchnorrTrial
import Pure.UniversalPrior.WeakReplayPrim
import Pure.UniversalPrior.SchnorrMenu

/-! Primitive-recursive projections shared by masked replays. -/
namespace UniversalPrior.Weak
open Primrec Atomless
open scoped Classical

theorem prim_sslots : Primrec₂ sslots := prim_indexed

theorem prim_masks : Primrec (fun s : SAgenda => s.map Prod.snd) :=
  list_map (g := fun (_ : SAgenda) (r : ℕ × Mask) => r.2) .id (snd.comp snd)

theorem prim_higher : Primrec₂ higher := by
  have h : PrimrecRel (fun r : ℕ × Mask => fun j => r.1 < j) := nat_lt.comp (fst.comp fst) snd
  exact prim_masks.comp (h.listFilter.comp fst snd)

theorem prim_lower : Primrec₂ lowerChunks := by
  have h : PrimrecRel (fun r : ℕ × Mask => fun j => j < r.1) := nat_lt.comp snd (fst.comp fst)
  exact list_map (g := fun (_ : SAgenda × ℕ) (r : ℕ × Mask) => r.2.1)
    (h.listFilter.comp fst snd) (fst.comp (snd.comp snd))

theorem prim_epoch : Primrec epoch := nat_max.comp (fst.comp unpair) (snd.comp unpair)


end UniversalPrior.Weak
