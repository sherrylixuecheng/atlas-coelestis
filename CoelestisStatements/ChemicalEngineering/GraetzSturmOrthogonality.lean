import Mathlib

/-!
# CE-10 · Orthogonality and energy identity for Graetz radial modes

For the regular-axis, fixed-temperature-wall boundary conditions, the
radial flux is J = rR' and its derivative is −«λ» r(1−r²)R. Integrating the
Wronskian gives orthogonality in the correct mixing-cup weight for distinct
separation constants. Integrating RJ gives the energy identity for a single
mode and the Rayleigh quotient when the weighted norm is positive. The
existence and completeness of the radial eigenfunctions remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ChemicalEngineering

/-- Poiseuille velocity factor times the cylindrical radial Jacobian. -/
def graetzRadialWeight (r : ℝ) : ℝ := r * (1 - r ^ 2)

/-- Distinct separation constants give orthogonality in the Graetz weight. -/
theorem graetz_radial_orthogonality (R S dR dS J K : ℝ → ℝ) («λ» μ : ℝ)
    (hR : Continuous R) (hS : Continuous S)
    (hRd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hSd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt S (dS r) r)
    (hJ : ∀ r ∈ uIcc (0 : ℝ) 1, J r = r * dR r)
    (hK : ∀ r ∈ uIcc (0 : ℝ) 1, K r = r * dS r)
    (hJd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt J (-«λ» * graetzRadialWeight r * R r) r)
    (hKd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt K (-μ * graetzRadialWeight r * S r) r)
    (hJ₀ : J 0 = 0) (hK₀ : K 0 = 0) (hR₁ : R 1 = 0) (hS₁ : S 1 = 0)
    (hDistinct : «λ» ≠ μ) :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * R r * S r) = 0 := by
  sorry
/-- The radial energy equals the separation constant times the weighted squared mode. -/
theorem graetz_radial_energy (R dR J : ℝ → ℝ) («λ» : ℝ)
    (hR : Continuous R) (hdR : Continuous dR)
    (hRd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hJ : ∀ r ∈ uIcc (0 : ℝ) 1, J r = r * dR r)
    (hJd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt J (-«λ» * graetzRadialWeight r * R r) r)
    (hJ₀ : J 0 = 0) (hR₁ : R 1 = 0) :
    (∫ r in (0 : ℝ)..1, r * (dR r)^2) =
      «λ» * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2) := by
  sorry
end Coelestis.ChemicalEngineering
