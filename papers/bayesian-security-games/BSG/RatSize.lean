module

public import BSG.RatEnc
public import ToTuring.Lib.Unary

/-! Computing the length of a structured input in unary. List elements contribute their
encoded lengths plus the two delimiters, with two more symbols for the empty tail. -/

@[expose] public section

namespace Groundwork

class Sizeable (α : Type) [Enc α] : Prop where
  compute : Unary (fun x : α => len x)

theorem Sizeable.unary_len (α : Type) [Enc α] [Sizeable α] :
    Unary (fun x : α => len x) := Sizeable.compute

variable {α β : Type} [Enc α] [Enc β]

theorem PolyT.unary_len [Sizeable β] {f : α → β} (hf : PolyT f) :
    Unary (fun x => len (f x)) := (Sizeable.unary_len β).comp hf

@[fun_prop] theorem PolyT.len' [Sizeable β] {f : α → β} (hf : PolyT f) :
    PolyT (fun x => len (f x)) := hf.unary_len.poly

instance : Sizeable Unit := ⟨Unary.const 2⟩
instance : Sizeable Bool := ⟨Unary.const 1⟩

instance : Sizeable ℕ := ⟨by
  simp only [len_nat, ← Nat.size_eq_bits_len]
  exact ((Unary.const 3).mul (Unary.of_length PolyT.id'.bits)).add (Unary.const 2)⟩

instance : Sizeable ℤ := ⟨by
  have h (z : ℤ) : len z = len z.natAbs + 3 := by rw [len_int, len_nat]
  simp only [h]
  exact PolyT.id'.natAbs.unary_len.add (Unary.const 3)⟩

instance : Sizeable ℚ := ⟨by
  simp only [len_rat]
  exact (PolyT.id'.num.unary_len.add PolyT.id'.den.unary_len).add (Unary.const 2)⟩

instance [Sizeable α] [Sizeable β] : Sizeable (α × β) := ⟨by
  have h (p : α × β) : len p = len p.1 + len p.2 + 2 := len_pair p.1 p.2
  simp only [h]
  exact (PolyT.id'.fst.unary_len.add PolyT.id'.snd.unary_len).add (Unary.const 2)⟩

instance [Sizeable α] : Sizeable (List α) := ⟨by
  have h : PolyT (fun l : List α => l.flatMap fun a => List.replicate (len a + 2) ()) :=
    PolyT.flatMap (f := fun _ a => List.replicate (len a + 2) ())
      (PolyT.id'.snd.unary_len.add (Unary.const 2)) PolyT.id'
  simpa only [len_list, List.length_flatMap, List.map_map, Function.comp_def,
    List.length_replicate] using (Unary.of_length h).add (Unary.const 2)⟩

end Groundwork
