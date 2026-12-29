import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MK-12 · Curvature first variation of a nonaxisymmetric radial graph

Use the local sphere chart (x, y, √(1 − x² − y²)) at the north pole. The
two chart directions are orthonormal there and the first derivatives of
the sphere metric vanish there. The perturbation h is C² at the chart
origin. The outward curvature is the sum of the principal curvatures,
with value 2/R on a sphere of radius R > 0.

Directional derivatives give the surface jets, with the mixed second
derivative recovered by polarization. Contracting the second fundamental
form with the inverse first fundamental form and differentiating at the
sphere gives −(2h + Δ_S h)/R². This is the curvature contribution to
the linearized Gibbs–Thomson condition. The moving-boundary diffusion
problem and spherical-harmonic completeness remain separate steps.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- The radial graph restricted to a straight line through the sphere chart origin. -/
noncomputable def mullinsSekerkaRadialChartLine (ρ : ℝ → ℝ) (x y v : ℝ) : Fin 3 → ℝ :=
  ![ρ v * (v * x), ρ v * (v * y), ρ v * Real.sqrt (1 - (x ^ 2 + y ^ 2) * v ^ 2)]

/-- The outward curvature trace of a surface jet. The Gram determinant is the squared
length of the cross product, so the trace uses its length cubed in the denominator. -/
noncomputable def mullinsSekerkaSurfaceJetCurvature
    (u v uu uv vv : Fin 3 → ℝ) : ℝ :=
  let n := u ⨯₃ v
  ((v ⬝ᵥ v) * (-(n ⬝ᵥ uu)) - 2 * (u ⬝ᵥ v) * (-(n ⬝ᵥ uv)) +
    (u ⬝ᵥ u) * (-(n ⬝ᵥ vv))) / (Real.sqrt (n ⬝ᵥ n)) ^ 3

/-- Curvature expressed in the radial jet: value s, first derivatives p and q, and
second derivatives a, b, c in the orthonormal frame at the chart origin. -/
noncomputable def mullinsSekerkaRadialJetCurvature (s p q a b c : ℝ) : ℝ :=
  mullinsSekerkaSurfaceJetCurvature ![s, 0, p] ![0, s, q]
    ![2 * p, 0, a - s] ![q, p, b] ![0, 2 * q, c - s]

/-- The curvature of the actual radial chart computed from its directional derivatives. -/
noncomputable def mullinsSekerkaRadialChartCurvature (ρ : ℝ → ℝ → ℝ) : ℝ :=
  let D (n : ℕ) (x y : ℝ) (i : Fin 3) := iteratedDeriv n
    (fun v => mullinsSekerkaRadialChartLine (fun w => ρ (w * x) (w * y)) x y v i) 0
  mullinsSekerkaSurfaceJetCurvature (D 1 1 0) (D 1 0 1) (D 2 1 0)
    (fun i => (D 2 1 1 i - D 2 1 0 i - D 2 0 1 i) / 2) (D 2 0 1)

/-- The first and second surface jets along any line in the sphere chart. -/
theorem mullinsSekerka_radial_chart_line_jets (ρ : ℝ → ℝ) (x y : ℝ)
    (hρ : ContDiffAt ℝ 2 ρ 0) :
    (fun i => iteratedDeriv 1 (fun v => mullinsSekerkaRadialChartLine ρ x y v i) 0) =
      ![ρ 0 * x, ρ 0 * y, deriv ρ 0] ∧
    (fun i => iteratedDeriv 2 (fun v => mullinsSekerkaRadialChartLine ρ x y v i) 0) =
      ![2 * deriv ρ 0 * x, 2 * deriv ρ 0 * y,
        iteratedDeriv 2 ρ 0 - ρ 0 * (x ^ 2 + y ^ 2)] := by
  sorry

/-- Exact curvature in terms of the general radial jet at a positive radius. -/
theorem mullinsSekerka_radial_jet_curvature_eq (s p q a b c : ℝ) (hs : 0 < s) :
    mullinsSekerkaRadialJetCurvature s p q a b c =
      ((s ^ 2 + q ^ 2) * (s ^ 2 - s * a + 2 * p ^ 2) -
        2 * (p * q) * (2 * p * q - s * b) +
        (s ^ 2 + p ^ 2) * (s ^ 2 - s * c + 2 * q ^ 2)) /
      (s ^ 2 * (Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2)) ^ 3) := by
  sorry

/-- The geometric curvature first variation for an arbitrary C² scalar
perturbation, with the spherical Laplacian evaluated in the orthonormal chart. -/
theorem mullinsSekerka_radial_chart_curvature_deriv (R : ℝ) (h : ℝ → ℝ → ℝ)
    (hR : 0 < R) (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0)) :
    HasDerivAt
      (fun t => mullinsSekerkaRadialChartCurvature (fun x y => R + t * h x y))
      (-(2 * h 0 0 + iteratedDeriv 2 (fun v => h v 0) 0 +
        iteratedDeriv 2 (fun v => h 0 v) 0) / R ^ 2) 0 := by
  sorry

end Coelestis.Microstructure
