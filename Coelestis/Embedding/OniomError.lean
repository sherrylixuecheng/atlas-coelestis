import FQChem.Multiscale.ChoosingLayers.ClassicalEnvironments
import Mathlib.Tactic

/-!
# EM-13 · Error control for subtractive ONIOM

The low-level full-system and model-system calculations need only agree in their
errors relative to the high level. The discrepancy of those errors gives a
pointwise energy bound and, with independent discrepancy bounds at two geometries,
a bound for the relative energy. The bounds are conditional on the supplied
transferability estimates, with both full and model energies on consistent scales.
-/
namespace Coelestis.Embedding

open FQChem.Multiscale

/-- The pointwise ONIOM error is the full-minus-model low-level error. -/
theorem oniom_error_identity (fullHigh fullLow modelHigh modelLow : ℝ → ℝ) (x : ℝ) :
    layered fullLow modelHigh modelLow x - fullHigh x =
      (fullLow x - fullHigh x) - (modelLow x - modelHigh x) := by
  unfold layered
  ring

/-- Transferability of the low-level error at two geometries controls the error
in their computed energy difference, even if the individual errors are large. -/
theorem oniom_relative_error_bound (fullHigh fullLow modelHigh modelLow : ℝ → ℝ)
    (x y εx εy : ℝ)
    (hx : |(fullLow x - fullHigh x) - (modelLow x - modelHigh x)| ≤ εx)
    (hy : |(fullLow y - fullHigh y) - (modelLow y - modelHigh y)| ≤ εy) :
    |(layered fullLow modelHigh modelLow y - layered fullLow modelHigh modelLow x) -
      (fullHigh y - fullHigh x)| ≤ εx + εy := by
  have hRewrite :
      (layered fullLow modelHigh modelLow y - layered fullLow modelHigh modelLow x) -
        (fullHigh y - fullHigh x) =
      (layered fullLow modelHigh modelLow y - fullHigh y) -
        (layered fullLow modelHigh modelLow x - fullHigh x) := by ring
  rw [hRewrite, oniom_error_identity, oniom_error_identity]
  exact (abs_sub _ _).trans (by linarith)

end Coelestis.Embedding
