import Coelestis.Bonding.MolecularVirial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for CB-16 · Molecular virial theorem

A scalar test with R = 2, E(r) = 1 − r, T(r) = 3, and V(r) = −2 − r.
The scaled-back energy is λ² − 2λ and is stationary at one.
The virial is nonzero and equals 2, checking the sign and the factor of R.
-/

namespace Coelestis.Bonding.Test

/-- This off-equilibrium scalar example satisfies the scaling and stationarity hypotheses
and yields a positive virial for a negative bond-length derivative. -/
example : 2 * (3 : ℝ) + (-2 - 2) = -2 * (-1) := by
  let E : ℝ → ℝ := fun r => 1 - r
  let T : ℝ → ℝ := fun _ => 3
  let V : ℝ → ℝ := fun r => -2 - r
  let W : ℝ → ℝ := fun scale => scale ^ 2 - 2 * scale
  have hEnergy : ∀ r > 0, E r = T r + V r := by
    intro r _
    dsimp [E, T, V]
    ring
  have hDerivative : HasDerivAt E (-1) 2 := by
    simpa [E] using (hasDerivAt_id (2 : ℝ)).const_sub 1
  have hKinetic : ContinuousAt T 2 := continuousAt_const
  have hScale : ∀ scale : ℝ, W scale = scale ^ 2 * T (scale * 2) + scale * V (scale * 2) := by
    intro scale
    dsimp [W, T, V]
    ring
  have hStationary : HasDerivAt W 0 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).sub
      ((hasDerivAt_id (1 : ℝ)).const_mul 2)
      using 1
    · rfl
    · norm_num
  exact diatomic_molecular_virial E T V W 2 (-1) (by norm_num) hEnergy hDerivative
    hKinetic (Filter.Eventually.of_forall hScale) hStationary

end Coelestis.Bonding.Test
