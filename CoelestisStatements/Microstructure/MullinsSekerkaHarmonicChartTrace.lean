import CoelestisStatements.Microstructure.MullinsSekerkaMixedDegreeFlow

/-!
# MK-12 · Angular Hessian trace of a harmonic homogeneous height

The chart trace needed for the one-sided Mullins–Sekerka curvature
term (1963), `mullins1963morphological`, doi:10.1063/1.1702607,
is the sum of the second derivatives along two orthonormal sphere
directions. After pulling the polynomial back by the orthogonal frame,
each chart line has the acceleration of the sphere. Its contribution
is minus the radial derivative. Harmonicity replaces the two ambient
tangential derivatives by minus the second radial derivative and
homogeneity evaluates both radial derivatives. The result gives the
exact spherical eigenvalue at every frame centre.

The harmonic polynomial submodule and orthogonal action are from
Apache-2.0 `gleason-theorem-lean` at commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`. This is a local sphere
chart identity for a harmonic homogeneous polynomial of one degree.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter SphericalHarmonics
open scoped Topology BigOperators

namespace Coelestis.Microstructure

/-- The Hessian trace in any orthonormal radial chart is the spherical
harmonic eigenvalue times the polynomial's value at the chart centre. -/
theorem mullinsSekerka_harmonic_frame_chart_trace (m : ℕ) (Q : Rotation) (P : Poly3)
    (hP : P ∈ harmonicHomogeneousSubmodule (m + 1)) :
    let H := mullinsSekerkaMixedFrameHeight Q P
    ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) ∧
    iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * H 0 0 := by
  sorry

end Coelestis.Microstructure
