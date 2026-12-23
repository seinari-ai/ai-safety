import Pure.UniversalPrior.Weak

namespace UniversalPrior

def prepend (y : Word) (β : Weak.Path) : Weak.Path := fun n => if h : n < y.length then y[n] else β (n-y.length)

@[simp] theorem prepend_add (y : Word) (β : Weak.Path) (n : ℕ) : prepend y β (y.length+n) = β n := by
  simp [prepend]

theorem pref_prepend (y : Word) (β : Weak.Path) (n : ℕ) :
    pref (prepend y β) (y.length+n) = y ++ pref β n := by
  unfold pref
  rw [List.ofFn_add]
  congr 1
  · apply List.ext_getElem <;> simp [prepend]
  · simp
end UniversalPrior
