import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusDirac

/-!
# Smooth Dirac zero modes at negative quantized flux

PP-65. On a rectangular magnetic two-torus of positive periods, a uniform
field of negative quantized flux has an N-dimensional smooth Dirac kernel.
Every zero mode has negative chirality. Reflection of the second coordinate
and exchange of spinor components transport the positive-flux result.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

/-- For flux `K Lx Ly = -2πN` with `N > 0`, the smooth kernel has dimension `N`
and every zero mode has chirality `-1`. -/
theorem smoothDirac_negative_flux_ker_finrank {K Lx Ly : ℝ} (hK : K < 0)
    (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = -(2 * Real.pi * N)) :
    FiniteDimensional ℂ (LinearMap.ker (smoothDirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (smoothDirac K Lx Ly)) = N ∧
      ∀ ψ ∈ LinearMap.ker (smoothDirac K Lx Ly), smoothChirality K Lx Ly ψ = -ψ := by
  sorry

end Coelestis.ParticlePhysics
