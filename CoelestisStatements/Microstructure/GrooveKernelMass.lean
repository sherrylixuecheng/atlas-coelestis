import CoelestisStatements.Microstructure.GrooveKernelProfile
import Mathlib

/-!
# MK-22 · Half-line mass and symmetry of the groove kernel

For an even Schwartz multiplier normalized to one at zero frequency,
Fourier inversion fixes the total mass of the real part of its transform.
Reflection gives half of that mass on the positive half-line and forces
its derivative to vanish at the origin. These are the two symmetry data
used to construct the Mullins similarity profile.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped FourierTransform SchwartzMap

namespace Coelestis.Microstructure

/-- The real transform of an even normalized multiplier has half-line
mass one half and zero derivative at the origin. -/
theorem groove_kernel_mass (f : 𝓢(ℝ, ℂ)) (h0 : f 0 = 1)
    (he : ∀ x : ℝ, f (-x) = f x) :
    let K := (𝓕 f).postcompCLM Complex.reCLM
    grooveTail K 0 = 1 / 2 ∧ deriv K 0 = 0 := by
  sorry

end Coelestis.Microstructure
