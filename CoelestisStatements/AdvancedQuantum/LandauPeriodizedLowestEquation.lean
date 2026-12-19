import CoelestisStatements.AdvancedQuantum.LandauPeriodizedGaussian

/-!
# QA-19 · Covariant lowest-level equation for magnetic periodization

The Gaussian periods and both first derivatives converge locally with a
common summable Gaussian majorant. Flux quantization and the choice of
oscillator center tie each vertical momentum to its translated center.
Termwise differentiation then gives the covariant annihilation equation
(∂x + i ∂y + 2αx)ψ = 0 for the actual periodized series.
The magnetic Laplacian domain and completeness of torus eigenstates remain
separate.
-/

set_option autoImplicit false
open Complex Set
namespace Coelestis.AdvancedQuantum


/-- The actual convergent lowest-level series satisfies the first-order
magnetic equation under flux quantization and the matching center. -/
theorem landau_periodized_lowest_equation
    (α Lx Ly center : ℝ) (N j : ℤ) (x y : ℝ)
    (hα : 0 < α) (hLx : 0 < Lx) (hLy : Ly ≠ 0)
    (hCenter : 2 * Real.pi * (j : ℝ) / Ly = 2 * α * center)
    (hFlux : 2 * Real.pi * (N : ℝ) / Ly = 2 * α * Lx) :
    deriv (fun u => landauPeriodizedGaussian α Lx Ly center N j u y) x +
      Complex.I * deriv (landauPeriodizedGaussian α Lx Ly center N j x) y +
      (↑(2 * α * x) : ℂ) * landauPeriodizedGaussian α Lx Ly center N j x y = 0 := by
  sorry

end Coelestis.AdvancedQuantum
