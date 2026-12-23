import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul

/-!
# FL-07 · Material transport of vorticity

Along a trajectory of an incompressible ideal flow, assume the stretching
equation ω′ = Aω, where A is the velocity gradient. Assume the inverse material
deformation gradient K obeys K′ = −KA. The product rule gives (Kω)′ = 0,
and the material vorticity vector pulled back by K is constant. In particular,
an initially irrotational particle remains irrotational if the deformation
gradient is invertible. Deriving the stretching equation from Euler and the
global geometry and flux of vortex tubes are outside this statement.
-/

namespace Coelestis.ContinuumMechanics

open scoped BigOperators Matrix

/-- The inverse deformation gradient pulls a stretched vorticity vector back
to a constant along the trajectory. -/
theorem helmholtz_material_vorticity (K A : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (ω : ℝ → Fin 3 → ℝ)
    (hK : ∀ t i j, HasDerivAt (fun s => K s i j) (-(K t * A t) i j) t)
    (hω : ∀ t j, HasDerivAt (fun s => ω s j) ((A t).mulVec (ω t) j) t)
    (s t : ℝ) : (K t).mulVec (ω t) = (K s).mulVec (ω s) := by
  sorry

/-- The initial zero of vorticity is transported when the deformation gradient
has the indicated inverse. -/
theorem helmholtz_preserves_zero_vorticity (K A : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (ω : ℝ → Fin 3 → ℝ)
    (hK : ∀ t i j, HasDerivAt (fun s => K s i j) (-(K t * A t) i j) t)
    (hω : ∀ t j, HasDerivAt (fun s => ω s j) ((A t).mulVec (ω t) j) t)
    (s t : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (hinv : B * K t = 1)
    (hs : ω s = 0) : ω t = 0 := by
  sorry

end Coelestis.ContinuumMechanics
