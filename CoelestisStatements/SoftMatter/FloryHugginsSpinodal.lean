import ComparatorChallenges.FloryHugginsSpinodal

/-!
# PS-03 · Multicomponent Flory–Huggins spinodal stability

For a finite mixture with positive degrees of polymerisation, symmetric
interactions with zero diagonal, and a composition in the open simplex,
stationarity and a positive definite tangential Hessian imply a strict local
minimum with a single Euclidean radius. Compactness of the unit tangent
directions gives a neighbourhood with positive tangential curvature, and the
one-dimensional restrictions along segments then give strict increase in
free energy away from the stationary point.
-/

namespace Coelestis.SoftMatter

/-- Sufficient spinodal stability criterion for an interior composition. -/
theorem floryHugginsSpinodal : ComparatorChallenges.FloryHugginsSpinodal.SpinodalCriterion := by
  sorry

end Coelestis.SoftMatter
