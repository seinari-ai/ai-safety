import Pure.UniversalPrior.WeightedBridge
import Pure.UniversalPrior.WeakFloor
import Pure.UniversalPrior.WeightedMeasure

namespace UniversalPrior.Weighted

theorem WeakTwo.random {w : Bias} {α : Weak.Path} (h : WeakTwo w α) : MuRandom (Bernoulli.law w.p) α :=
  Weak.CylinderLaw.random (ν := coin w) (cyl_mass w) (Bernoulli.source w.comp) h

#print axioms WeakTwo.random
end UniversalPrior.Weighted
