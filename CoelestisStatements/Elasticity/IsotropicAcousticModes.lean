import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Isotropic elastic plane-wave modes (EA-24)

For a unit propagation direction in a homogeneous isotropic solid, the
Christoffel tensor is the shear term plus a rank-one longitudinal term.
Decomposing a polarization into its parallel and perpendicular parts gives
the complete list of acoustic eigenvalues and the nonnegative wave speeds.
The acoustic eigenproblem is the starting point of this result.
-/

namespace Coelestis.Elasticity

open Matrix

/-- Action of the isotropic acoustic tensor, without division by mass density. -/
def isotropicAcousticAction (lam μ : ℝ) (n u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => μ * u i + (lam + μ) * (n ⬝ᵥ u) * n i

/-- The longitudinal and transverse polarizations carry the two Lamé eigenvalues. -/
theorem isotropic_acoustic_polarizations (lam μ : ℝ) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) :
    isotropicAcousticAction lam μ n n = (lam + 2 * μ) • n ∧
      ∀ u, n ⬝ᵥ u = 0 → isotropicAcousticAction lam μ n u = μ • u := by
  sorry

/-- A nonzero polarization in the isotropic acoustic eigenproblem has squared speed
either longitudinal or transverse. The speeds are its nonnegative square roots. -/
theorem isotropic_acoustic_speed (lam μ : ℝ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c)
    {n u : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hu : u ≠ 0)
    (hmode : isotropicAcousticAction lam μ n u = (ρ * c ^ 2) • u) :
    c = Real.sqrt ((lam + 2 * μ) / ρ) ∨ c = Real.sqrt (μ / ρ) := by
  sorry

end Coelestis.Elasticity
