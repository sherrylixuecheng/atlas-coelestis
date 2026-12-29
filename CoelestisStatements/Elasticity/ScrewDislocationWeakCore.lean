import CoelestisStatements.Elasticity.ScrewDislocation
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-05 · Distributional curl and equilibrium of a Volterra screw dislocation

The native anti-plane displacement gradient and stresses of a straight
screw dislocation act on compactly supported C¹ test functions on the
whole Cartesian transverse plane. The weak curl uses
`∂ₓ βᵧ − ∂ᵧ βₓ` and gives a signed Burgers point source. The weak
divergence of the native shear stress vanishes through the core.
Both displayed integrands are absolutely integrable despite the
off-core inverse-radius singularity. Polar change of variables cancels
the radial singularity, and one-dimensional integration computes the
radial and angular derivatives of the tests.
-/

namespace Coelestis.Elasticity

open MeasureTheory Set

/-- The Cartesian weak-curl pairing density `βₓ ∂ᵧφ − βᵧ ∂ₓφ`. -/
noncomputable def screwWeakCurlDensity (b : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  screwGradX b p.1 p.2 * fderiv ℝ φ p (0, 1) -
    screwGradY b p.1 p.2 * fderiv ℝ φ p (1, 0)

/-- Native shear stresses contracted with the Cartesian gradient of an
anti-plane virtual displacement. -/
noncomputable def screwWeakStressDensity (μ b : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  screwStressXZ μ b p.1 p.2 * fderiv ℝ φ p (1, 0) +
    screwStressYZ μ b p.1 p.2 * fderiv ℝ φ p (0, 1)

/-- The distributional curl is the signed Burgers parameter times the
Dirac point source. The actual Cartesian test pairing is integrable. -/
theorem screw_dislocation_weak_curl (b : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (screwWeakCurlDensity b φ) ∧
      (∫ p, screwWeakCurlDensity b φ p) = b * φ (0, 0) := by
  sorry

/-- The native shear stress is weakly divergence-free on the transverse
plane including the core. The shear stress test pairing is integrable. -/
theorem screw_dislocation_weak_stress_equilibrium (μ b : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (screwWeakStressDensity μ b φ) ∧
      (∫ p, screwWeakStressDensity μ b φ p) = 0 := by
  sorry

end Coelestis.Elasticity
