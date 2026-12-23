import Pure.UniversalPrior.WeightedMeasure
import Pure.UniversalPrior.Demuth

/-! Every bias uses the same forcing and effective-open approximation
arguments. Its product law supplies the mass of an enumerable open. -/
namespace UniversalPrior.Weighted
open Weak

abbrev KClosed (w : Bias) := Relative.KClosed (coin w)
abbrev WeakTwo (w : Bias) := Relative.WeakTwo (coin w)
abbrev SchnorrTest (w : Bias) := Relative.SchnorrTest (coin w)
abbrev KSchnorr (w : Bias) := Relative.Schnorr (coin w)
abbrev LimitTest (w : Bias) := Relative.LimitTest (coin w)
abbrev PassLimits (w : Bias) := Relative.PassLimits (coin w)

theorem lowerOpens (w : Bias) : Relative.LowerOpens (coin w) := fun {_} _ {_} h => lower_opens w h
end UniversalPrior.Weighted
