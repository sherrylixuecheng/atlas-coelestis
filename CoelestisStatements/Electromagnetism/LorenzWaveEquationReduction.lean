import ContinuumMechanics.Elastostatics.Variational
import Mathlib.Tactic

/-!
# The Lorenz-gauge wave reduction of Maxwell's equations (EL-53)

In flat Cartesian coordinates the field tensor is the antisymmetrized raised
gradient. Its ordinary divergence equals the wave operator of the potential
minus a raised gradient of its divergence. For a Lorenz-gauge potential the
last term vanishes, leaving the inhomogeneous wave equation componentwise.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset
open scoped ContDiff

/-- In Lorenz gauge the divergence of the field tensor is the wave operator on the potential. -/
theorem lorenz_field_divergence_wave {n : ℕ} (η : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hLorenz : (fun x => ∑ i, pd (A i) i x) = 0) (j : Fin n) (x : Fin n → ℝ) :
    (∑ i, pd (fun y => η i * pd (A j) i y - η j * pd (A i) j y) i x) =
      ∑ i, η i * pd (pd (A j) i) i x := by
  sorry

end Coelestis.Electromagnetism
