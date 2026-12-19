import CoelestisStatements.Electromagnetism.Reciprocity
import CoelestisStatements.Electromagnetism.ParaxialKernelError
import Mathlib.Tactic

/-!
# EL-10 · Paraxial error for the Kirchhoff normal derivative

The exact normal-derivative kernel contains two normalized powers of the
obliquity ratio z/d, of degrees two and three. Jointly bounding the
obliquity and quadratic phase replacements gives a uniform
kernel estimate and its L¹-weighted estimate over the aperture. Boundary
traces are supplied in Kirchhoff's scalar model.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Electromagnetism

/-- Replace d by its quadratic paraxial distance in the oscillatory phase. -/
noncomputable def kirchhoffParaxialPhase (k z : ℝ) (x r : ScreenPlane) : ℂ :=
  diffractionPhase (k * (z + ‖x - r‖ ^ 2 / (2 * z)))

/-- Axial-amplitude approximation of the outgoing normal-derivative kernel. -/
noncomputable def kirchhoffParaxialNormal (k z : ℝ) (x r : ScreenPlane) : ℂ :=
  (-(k : ℂ) * Complex.I + (z : ℂ)⁻¹) * kirchhoffParaxialPhase k z x r / z

/-- Uniform bound for a kernel with an arbitrary nonnegative integer power
of the obliquity ratio. Here s is squared transverse displacement. -/
theorem paraxial_obliquity_power_error (k z s : ℝ) (n : ℕ) (hz : 0 < z) (hs : 0 ≤ s) :
    ‖((z / Real.sqrt (z ^ 2 + s) : ℝ) : ℂ) ^ n *
        diffractionPhase (k * Real.sqrt (z ^ 2 + s)) -
        diffractionPhase (k * (z + s / (2 * z)))‖ ≤
      n * (s / (2 * z ^ 2)) + |k| * (s ^ 2 / (8 * z ^ 3)) := by
  sorry
/-- Uniform pointwise error for the actual Kirchhoff normal derivative. -/
theorem kirchhoff_paraxial_normal_error (k z : ℝ) (x r : ScreenPlane) (hz : 0 < z) :
    let s := ‖x - r‖ ^ 2
    let amplitude := s / (2 * z ^ 2)
    let phase := |k| * (s ^ 2 / (8 * z ^ 3))
    ‖kirchhoffGreenNormalDeriv k z x r - kirchhoffParaxialNormal k z x r‖ ≤
      (|k| * (2 * amplitude + phase) + (3 * amplitude + phase) / z) / z := by
  sorry
/-- On an aperture bounded in squared distance from x, a pointwise kernel
error yields the corresponding L¹-weighted error in the U ∂ₙG contribution. -/
theorem kirchhoff_paraxial_normal_aperture_error
    (k z S : ℝ) (A : Set ScreenPlane) (U : ScreenPlane → ℂ) (x : ScreenPlane)
    (hz : 0 < z) (hS : 0 ≤ S) (hU : IntegrableOn U A)
    (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖^2 ≤ S) :
    let amp := S / (2 * z^2)
    let phase := |k| * (S^2 / (8 * z^3))
    ‖∫ r in A, U r * (kirchhoffGreenNormalDeriv k z x r -
      kirchhoffParaxialNormal k z x r)‖ ≤
      ((|k| * (2 * amp + phase) + (3 * amp + phase) / z) / z) * ∫ r in A, ‖U r‖ := by
  sorry
end Coelestis.Electromagnetism
