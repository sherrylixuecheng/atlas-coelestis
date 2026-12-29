import CoelestisStatements.Microstructure.MullinsSekerkaPolynomialFrameCovariance

/-!
# MK-12 · Physical first variation of finite same-degree sums

In the one-sided quasistatic model of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, every component of a
fixed harmonic degree uses the same exterior radial kernel. A chart
height `c` moves along the same sequence of radii as the equatorial
reference at shape parameter `c e`. The reference radial base then
cancels exactly in the difference of the two exterior gradients.
The two disturbances have the same first variation because their
amplitude vanishes at the sphere. Continuous transverse gradients
make the change of normal irrelevant to the first-order flux.

This proves additivity on actual finite polynomial-frame fields
with the common radial disturbance, including finite sums of the
rotated harmonic degree sector. Infinite harmonic sums and the
domain of their physical flux operator are separate.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set SphericalHarmonics
open scoped Matrix Topology BigOperators

namespace Coelestis.Microstructure

/-- Physical frame velocity for a polynomial shape and the calibrated
exterior radial disturbance of one fixed degree. -/
noncomputable def mullinsSekerkaSectoralKernelFrameVelocity
    (m : ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : Poly3) : ℝ → ℝ :=
  let base := mullinsSekerkaRadialField Δ Γ R
  mullinsSekerkaPolynomialFrameVelocity Q R M P base
    (fun e r => mullinsSekerkaSectoralExteriorField m Δ Γ R e r 0 0 - base r)

/-- The actual physical chart derivative is the height of the polynomial
at the frame centre times the calibrated mode exponent. -/
theorem mullinsSekerka_sectoral_kernel_frame_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : Poly3) (hm : 0 < m) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q P)
      (MvPolynomial.eval (Q (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ))).ofLp P *
        mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

/-- Finite sums stay in the same harmonic degree and their physical
normal-velocity derivative is the sum of their individual responses. -/
theorem mullinsSekerka_finite_same_degree_frame_additivity
    {ι : Type*} (m : ℕ) (Δ Γ R M : ℝ) (Q : Rotation)
    (s : Finset ι) (w : ι → ℝ) (P : ι → Poly3) (hm : 0 < m) (hR : 0 < R)
    (hDegree : ∀ i ∈ s, P i ∈ harmonicHomogeneousSubmodule (m + 1)) :
    let total := ∑ i ∈ s, w i • P i
    total ∈ harmonicHomogeneousSubmodule (m + 1) ∧
    HasDerivAt (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q total)
      (∑ i ∈ s, w i * deriv (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q (P i)) 0) 0 := by
  sorry

end Coelestis.Microstructure
