import CoelestisStatements.Microstructure.MullinsSekerkaHarmonicFlowSector

/-!
# MK-12 · Finite mixtures of harmonic shape degrees

For the one-sided quasistatic exterior model of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, add finitely
many polynomial heights and their separately calibrated radial
fields. The sum perturbs a single radius in each chart and has one
outward normal. The vanishing base amplitude of each disturbance
makes its radial first variation independent of the other degrees'
displacements. The tangential gradient contributes zero at first
order. Thus the joint physical derivative is the sum of the sector
responses, with each degree retaining its own exponent.

The field uses the same sectoral calibration as the fixed-degree
construction. For harmonic homogeneous inputs this gives the finite
spectral sum. This is a frozen-radius first variation; it does not
assert exact nonlinear Gibbs–Thomson matching or convergence of
infinite mixtures. The polynomial and frame notation comes from
Apache-2.0 `gleason-theorem-lean` at commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set SphericalHarmonics
open scoped Matrix Topology BigOperators

namespace Coelestis.Microstructure

/-- A polynomial height in the radial sphere chart centred at the frame's north pole. -/
noncomputable def mullinsSekerkaMixedFrameHeight (Q : Rotation) (P : Poly3) (x y : ℝ) : ℝ :=
  MvPolynomial.eval (Q (WithLp.toLp 2
    (![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : Fin 3 → ℝ))).ofLp P

/-- One joint interface and exterior field, with a separately calibrated
radial kernel for each entry of the finite mixture. -/
noncomputable def mullinsSekerkaMixedFrameVelocity {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : ι → Poly3) : ℝ → ℝ :=
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  let base := mullinsSekerkaRadialField Δ Γ R
  mullinsSekerkaMovingExteriorVelocity R M
    (fun x y => ∑ i ∈ modes, H i x y)
    (fun e r x y => base r + ∑ i ∈ modes,
      (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base r) * H i x y)

/-- The common moving interface has the sum of the separately calibrated
responses. When each input belongs to its harmonic homogeneous degree,
this is the physical first-order velocity on a finite spectral sum. -/
theorem mullinsSekerka_mixed_frame_velocity_deriv {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : ι → Poly3)
    (hm : ∀ i ∈ modes, 0 < m i) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaMixedFrameVelocity modes m Δ Γ R M Q P)
      (∑ i ∈ modes, mullinsSekerkaMixedFrameHeight Q (P i) 0 0 *
        mullinsSekerkaModeGrowth (m i) Δ Γ R M) 0 := by
  sorry

end Coelestis.Microstructure
