import Coelestis.QuantumFieldTheory.AffineDysonOrdering
namespace Coelestis.QuantumFieldTheory
open scoped Interval
example (A : ℝ) :
    (∫ s in (0 : ℝ)..1, (A + s • (0 : ℝ)) *
      (∫ u in (0 : ℝ)..s, A + u • (0 : ℝ))) =
      (1 / 2 : ℝ) • (A*A) := by
  rw [affine_dyson_second]
  simp
end Coelestis.QuantumFieldTheory
