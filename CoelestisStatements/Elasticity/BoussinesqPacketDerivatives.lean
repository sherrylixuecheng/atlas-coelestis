import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
# EA-22 · Differentiation of half-space Fourier packets

A depth mode has amplitude affine in depth times the decaying exponential.
Exponential Fourier moments of both coefficients allow differentiation through the
superposition in any line direction, even at the boundary. The differentiated
coefficient pair has the same moment property, so the derivative can be iterated.

This class is chosen for Gaussian-regularized pressures. The exponential moments
permit extending the integral across depth zero for differentiation and do not
require extending the material into the region of negative depth.
A separate damped moment class differentiates packets at positive depths
using a neighborhood bounded away from the surface.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- The exponential moments sufficient for differentiating a half-space packet. -/
def boussinesqPacketMoments (A B : ℂ → ℂ) : Prop :=
  Measurable A ∧ Measurable B ∧
    ∀ R : ℝ, Integrable (fun ξ : ℂ => exp (R * ‖ξ‖) * (‖A ξ‖ + ‖B ξ‖))

/-- Positive-depth moments use only exponential damping. Their coefficients may
have insufficient moments for differentiation at the boundary. -/
def boussinesqPacketDampedMoments (A B : ℂ → ℂ) : Prop :=
  Measurable A ∧ Measurable B ∧
    ∀ R : ℝ, 0 < R → Integrable (fun ξ : ℂ => exp (-R * ‖ξ‖) * (‖A ξ‖ + ‖B ξ‖))

/-- The complex logarithmic derivative of a packet's exponential in direction (v,s). -/
noncomputable def boussinesqPacketRate (v : ℂ) (s : ℝ) (ξ : ℂ) : ℂ :=
  Complex.I * Complex.ofReal (2 * π * ⟪v, ξ⟫_ℝ) -
    Complex.ofReal (2 * π * ‖ξ‖ * s)

/-- Fourier superposition of an affine-exponential depth packet. -/
noncomputable def boussinesqPacket (A B : ℂ → ℂ) (x : ℂ) (z : ℝ) : ℂ :=
  ∫ ξ : ℂ, Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))

/-- Exponential coefficient moments make a packet absolutely integrable at every depth. -/
theorem boussinesq_packet_integrable {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x : ℂ) (z : ℝ) :
    Integrable (fun ξ => Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))) := by
  sorry

/-- Differentiation under the Fourier integral, with the same moment class for
the differentiated coefficients. -/
theorem boussinesq_packet_hasDerivAt {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x v : ℂ) (z s : ℝ) :
    let D := boussinesqPacketRate v s
    let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
    let B' := fun ξ => D ξ * B ξ
    boussinesqPacketMoments A' B' ∧
      HasDerivAt (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s))
        (boussinesqPacket A' B' x z) 0 := by
  sorry

/-- Damped moments give absolute convergence at each positive depth. -/
theorem boussinesq_packet_integrable_of_pos {A B : ℂ → ℂ}
    (h : boussinesqPacketDampedMoments A B) (x : ℂ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun ξ => Complex.exp (boussinesqPacketRate x z ξ) * (A ξ + B ξ * (z : ℂ))) := by
  sorry

/-- Interior differentiation under the Fourier integral needs only damped moments.
The resulting coefficient pair still has damped moments, permitting iteration. -/
theorem boussinesq_packet_hasDerivAt_of_pos {A B : ℂ → ℂ}
    (h : boussinesqPacketDampedMoments A B) (x v : ℂ) {z : ℝ} (hz : 0 < z) (s : ℝ) :
    let D := boussinesqPacketRate v s
    let A' := fun ξ => D ξ * A ξ + B ξ * (s : ℂ)
    let B' := fun ξ => D ξ * B ξ
    boussinesqPacketDampedMoments A' B' ∧
      HasDerivAt (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s))
        (boussinesqPacket A' B' x z) 0 := by
  sorry

/-- A first line derivative of the packet depends continuously on depth, including
at the boundary. The exponential moments make this a two-sided continuity statement. -/
theorem boussinesq_packet_derivative_continuous_depth {A B : ℂ → ℂ}
    (h : boussinesqPacketMoments A B) (x v : ℂ) (s : ℝ) :
    Continuous (fun z : ℝ =>
      deriv (fun t : ℝ => boussinesqPacket A B (x + t • v) (z + t * s)) 0) := by
  sorry

/-- Directional derivative along a horizontal direction v and depth direction s. -/
noncomputable def boussinesqLineDerivative (v : ℂ) (s : ℝ) (f : ℂ → ℝ → ℂ)
    (x : ℂ) (z : ℝ) : ℂ :=
  deriv (fun t : ℝ => f (x + t • v) (z + t * s)) 0

/-- Cartesian Laplacian of a complex displacement component. -/
noncomputable def boussinesqLaplacian (f : ℂ → ℝ → ℂ) (x : ℂ) (z : ℝ) : ℂ :=
  boussinesqLineDerivative 1 0 (boussinesqLineDerivative 1 0 f) x z +
  boussinesqLineDerivative Complex.I 0 (boussinesqLineDerivative Complex.I 0 f) x z +
  boussinesqLineDerivative 0 1 (boussinesqLineDerivative 0 1 f) x z

/-- The harmonic part of the packet exponential cancels in the actual Cartesian
Laplacian, leaving only the derivative of the affine depth coefficient. -/
theorem boussinesq_packet_laplacian {A B : ℂ → ℂ} (h : boussinesqPacketMoments A B)
    (x : ℂ) (z : ℝ) :
    boussinesqLaplacian (boussinesqPacket A B) x z =
      boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * B ξ) 0 x z := by
  sorry

/-- At positive depth, the harmonic part of the packet exponential cancels in the actual Cartesian
Laplacian, leaving only the derivative of the affine depth coefficient. -/
theorem boussinesq_packet_laplacian_of_pos {A B : ℂ → ℂ} (h : boussinesqPacketDampedMoments A B)
    (x : ℂ) {z : ℝ} (hz : 0 < z) :
    boussinesqLaplacian (boussinesqPacket A B) x z =
      boussinesqPacket (fun ξ => Complex.ofReal (-(2 * (2 * π * ‖ξ‖))) * B ξ) 0 x z := by
  sorry

end Coelestis.Elasticity
