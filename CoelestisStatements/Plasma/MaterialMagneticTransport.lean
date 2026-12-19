import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul

/-!
# PL-06 · Material conservation of the magnetic Cauchy quantity

Along an ideal-MHD material trajectory, let A be the velocity gradient, θ the
expansion rate, K the inverse deformation gradient, and J the volume Jacobian.
The stretching and compression law B′ = AB − θB, the inverse evolution
K′ = −KA, and J′ = θJ imply (JKB)′ = 0. The material equations are hypotheses.
Their derivation from the spatial MHD equations and flux integration over
moving surfaces are outside this statement.
-/

namespace Coelestis.Plasma

open scoped BigOperators Matrix

/-- The compressible material induction and deformation equations conserve
the pullback of the magnetic field weighted by the volume Jacobian. -/
theorem magnetic_material_cauchy_invariant
    (K A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ → Fin 3 → ℝ) (J θ : ℝ → ℝ)
    (hK : ∀ t i j, HasDerivAt (fun s => K s i j) (-(K t * A t) i j) t)
    (hB : ∀ t j, HasDerivAt (fun s => B s j) ((A t).mulVec (B t) j - θ t * B t j) t)
    (hJ : ∀ t, HasDerivAt J (θ t * J t) t) (s t : ℝ) :
    J t • (K t).mulVec (B t) = J s • (K s).mulVec (B s) := by
  sorry

end Coelestis.Plasma
