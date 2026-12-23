import Pure.UniversalPrior.WeakRound

/-! The current test command records all irrevocable cuts of this round
and the temporary bans from higher priority trials. -/
namespace UniversalPrior.Weak

open Primrec

theorem prim_span : Primrec span := nat_add.comp (nat_mul.comp (const 2) .id) (const 6)

theorem prim_early : Primrec₂ early :=
  list_append.comp snd (bits_prim.comp (prim_span.comp fst) (const 0))

def layerWords (d : ℕ) := (List.range (2^d)).map (bits d)

theorem prim_layerWords : Primrec layerWords := list_map (list_range.comp prim_pow2) bits_prim

theorem in_layerWords {d : ℕ} {x : Word} : x ∈ layerWords d ↔ x.length = d := by
  constructor
  · intro h; obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; exact bits_length _ _
  · rintro rfl
    obtain ⟨a,ha,he⟩ := bits_surj x
    exact List.mem_map.mpr ⟨a,List.mem_range.mpr ha,he⟩

theorem nodup_layerWords (d : ℕ) : (layerWords d).Nodup :=
  List.Nodup.map_on (fun _ hx _ hy => bits_inj (List.mem_range.mp hx) (List.mem_range.mp hy)) List.nodup_range

abbrev Guard := ℕ × Round × ℕ × List Word × List Hole × Word

def localZone (v : Round) (l : List Word) : Set Path :=
  cyl v.1 ∩ {α | ∀ y ∈ l, α ∉ cyl y}

def reject (P : ℕ → Set Path) (z : Guard) :=
  ¬ thick z.1 ((P z.2.2.1 ∩ localZone z.2.1 z.2.2.2.1) ∩ clear z.1 z.2.2.2.2.1) z.2.2.2.2.2

end UniversalPrior.Weak
