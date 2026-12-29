import CoelestisStatements.Elasticity.BoussinesqDirectNormalTrace
import CoelestisStatements.Elasticity.BoussinesqPacketDerivatives
import CoelestisStatements.Elasticity.HertzGaussianPressureLimit

/-!
# EA-22 · Traction of synthesized half-space elastic displacements

The horizontal component along a real plane vector v is synthesized from the longitudinal
mode by projection on the wavevector and the sine quadrature. The normal component is
the existing inward-mode superposition. Exponential spectral moments justify
differentiating the displacement integrals in Cartesian line directions. The induced
Cauchy shear stress at the surface vanishes in every horizontal direction, and the
normal stress is minus the imposed pressure. The outward traction therefore has
positive inward normal component equal to the pressure.

The moments hold for positive finite Gaussian smoothing of an integrable load,
including the square-root Hertz load. The origin of frequency space is discarded
only as a null set. The regularized displacement obeys the Cartesian Navier–Lamé equations. These formulas
do not assert convergence of its derivatives as smoothing is removed.
A separate interior result identifies the actual differentiated Cauchy stress
with the traction multipliers under positively damped spectral moments.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- Exponential frequency moments, including absolute integrability of the inverse radius. -/
def boussinesqPressureMoments (P : ℂ → ℂ) : Prop :=
  Measurable P ∧ ∀ R : ℝ,
    Integrable (fun ξ : ℂ => exp (R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * ‖P ξ‖))

/-- Spectral moments with positive-depth damping and an integrable low-frequency pole. -/
def boussinesqPressureDampedMoments (P : ℂ → ℂ) : Prop :=
  Measurable P ∧ ∀ R : ℝ, 0 < R →
    Integrable (fun ξ : ℂ => exp (-R * ‖ξ‖) * ((1 + ‖ξ‖⁻¹) * ‖P ξ‖))

/-- Cartesian horizontal projection of the longitudinal displacement superposition. -/
noncomputable def boussinesqTangentialSuperposition (lam μ : ℝ) (p : ℂ → ℝ) (v x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) *
    (-Complex.I * Complex.ofReal (⟪v, ξ⟫_ℝ / ‖ξ‖)) *
    𝓕 (fun y => Complex.ofReal (p y)) ξ *
    Complex.ofReal (boussinesqLongitudinalMode lam μ (2 * π * ‖ξ‖) 1 z)

/-- Surface Cauchy shear and normal stress obtained by differentiating the synthesized fields. -/
theorem boussinesq_synthesized_surface_traction {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hp : Continuous p) (hpInt : Integrable p)
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    (∀ v : ℂ, (μ : ℂ) * (deriv (U v x) 0 + deriv (fun t : ℝ => W (x + t • v) 0) 0) = 0) ∧
    (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) 0) 0 +
      deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) 0) 0) +
      ((lam + 2 * μ : ℝ) : ℂ) * deriv (W x) 0 = -Complex.ofReal (p x) := by
  sorry

/-- Every positive finite Gaussian smoothing of a nonnegative bounded integrable pressure
has the spectral moments required for differentiating the elastic displacement. -/
theorem hertz_gaussian_pressure_moments {p : ℂ → ℝ} (hp : Measurable p) (hpInt : Integrable p)
    {M c : ℝ} (hc : 0 < c) (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) :
    boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (hertzGaussianPressure c p y))) := by
  sorry

/-- The synthesized surface traction for a Gaussian-regularized load is the imposed
regularized pressure, with zero shear. No Fourier integrability of the original
pressure is assumed. -/
theorem hertz_gaussian_synthesized_traction {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hp : Measurable p) (hpInt : Integrable p) {M c : ℝ} (hc : 0 < c)
    (hBounds : ∀ y, 0 ≤ p y ∧ p y ≤ M) (x : ℂ) :
    let q := hertzGaussianPressure c p
    let U := boussinesqTangentialSuperposition lam μ q
    let W := boussinesqInwardSuperposition lam μ q
    (∀ v : ℂ, (μ : ℂ) * (deriv (U v x) 0 + deriv (fun t : ℝ => W (x + t • v) 0) 0) = 0) ∧
    (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) 0) 0 +
      deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) 0) 0) +
      ((lam + 2 * μ : ℝ) : ℂ) * deriv (W x) 0 = -Complex.ofReal (q x) := by
  sorry

/-- The Cauchy stresses of the differentiated displacement integrals have the same
limits from positive depth as their values at the surface. -/
theorem boussinesq_synthesized_traction_limits {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hp : Continuous p) (hpInt : Integrable p)
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    (∀ v : ℂ, Tendsto
      (fun z : ℝ => (μ : ℂ) * (deriv (fun t : ℝ => U v x (z + t)) 0 +
        deriv (fun t : ℝ => W (x + t • v) z) 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    Tendsto (fun z : ℝ =>
      (lam : ℂ) * (deriv (fun t : ℝ => U 1 (x + t • (1 : ℂ)) z) 0 +
        deriv (fun t : ℝ => U Complex.I (x + t • Complex.I) z) 0) +
        ((lam + 2 * μ : ℝ) : ℂ) * deriv (fun t : ℝ => W x (z + t)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.ofReal (p x))) := by
  sorry

/-- The synthesized displacement obeys the actual static Cartesian Navier–Lamé
equation. Both horizontal projections and the inward component are checked by
differentiating the displacement integrals. -/
theorem boussinesq_synthesized_equilibrium {lam μ : ℝ} (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) (z : ℝ)
    (_hz : 0 ≤ z) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) y t + boussinesqLineDerivative 0 1 W y t
    (∀ v : ℂ, (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0) ∧
    (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0 := by
  sorry

/-- Actual Cartesian Navier–Lamé equilibrium at positive depth. The Fourier
spectrum is required to have damped moments only. -/
theorem boussinesq_synthesized_equilibrium_of_pos {lam μ : ℝ} (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) {p : ℂ → ℝ}
    (hP : boussinesqPressureDampedMoments (𝓕 (fun y => Complex.ofReal (p y)))) (x : ℂ) {z : ℝ} (hz : 0 < z) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    let div := fun y t => boussinesqLineDerivative 1 0 (U 1) y t +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) y t + boussinesqLineDerivative 0 1 W y t
    (∀ v : ℂ, (μ : ℂ) * boussinesqLaplacian (U v) x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative v 0 div x z = 0) ∧
    (μ : ℂ) * boussinesqLaplacian W x z +
      ((lam + μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 div x z = 0 := by
  sorry

/-- The actual synthesized stresses at positive depth equal the normal and shear
Fourier multipliers. Damping supplies all derivative moments used here. The normal
quantity on the right is outward traction, while the left is Cauchy stress. -/
theorem boussinesq_synthesized_interior_traction {lam μ : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (p : ℂ → ℝ)
    (hP : boussinesqPressureDampedMoments (𝓕 (fun y => Complex.ofReal (p y))))
    (x : ℂ) {z : ℝ} (hz : 0 < z) :
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    (∀ v : ℂ, (μ : ℂ) * (boussinesqLineDerivative 0 1 (U v) x z +
      boussinesqLineDerivative v 0 W x z) = boussinesqShearTractionMultiplier p v x z) ∧
    (lam : ℂ) * (boussinesqLineDerivative 1 0 (U 1) x z +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) x z) +
      ((lam + 2 * μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 W x z =
      -boussinesqNormalTractionMultiplier p x z := by
  sorry

end Coelestis.Elasticity
