import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.LinearCombination

/-!
# PS-35 · Third density coefficient of the Percus–Yevick inverse compressibility

Theory: hard spheres at packing fraction `η`. The Percus–Yevick compressibility route gives
`(1 + 2η)²/(1 - η)⁴`.

Results. (1) Its expansion is `1 + 8η + 30η² + 76η³ + o(η³)`. (2) A function that agrees with it
for all small positive `η` must have the cubic coefficient `76`. (3) With the literature value of
the fourth virial coefficient, `B₄/B₂³ = 2707/4480 + 219√2/(2240π) - 4131 arccos(1/3)/(4480π)`
(Boltzmann; Lyberg, arXiv:cond-mat/0410080), which enters as a definition, the true cubic
coefficient `4 · 64 · B₄/B₂³` is below `76`. So the identity is a property of the closure.

Proof idea: exact polynomial remainder; continuity at zero; `cos (6/5) > 1/3` and `π < 3.1416`.
Catalogue id: PS-35. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- The cubic Taylor quotient of the Percus–Yevick inverse compressibility tends to `76`. -/
theorem percusYevick_cubic_coefficient :
    Tendsto (fun η : ℝ => ((1 + 2 * η) ^ 2 / (1 - η) ^ 4 - (1 + 8 * η + 30 * η ^ 2)) / η ^ 3)
      (𝓝[>] 0) (𝓝 76) := by
  sorry

/-- Any function with cubic coefficient `c` that equals the Percus–Yevick form at all small
positive packing fractions has `c = 76`. -/
theorem percusYevick_forces_cubic_coefficient {Z : ℝ → ℝ} {c : ℝ}
    (hExpansion : Tendsto (fun η : ℝ => (Z η - (1 + 8 * η + 30 * η ^ 2)) / η ^ 3)
      (𝓝[>] 0) (𝓝 c))
    (hEq : ∀ᶠ η in 𝓝[>] (0 : ℝ), Z η = (1 + 2 * η) ^ 2 / (1 - η) ^ 4) : c = 76 := by
  sorry

/-- Literature value of `B₄/B₂³` for three-dimensional hard spheres. -/
noncomputable def hardSphereFourthVirialRatio : ℝ :=
  2707 / 4480 + 219 * Real.sqrt 2 / (2240 * Real.pi) -
    4131 * Real.arccos (1 / 3) / (4480 * Real.pi)

/-- The true cubic coefficient `4 B₄/v³ = 256 B₄/B₂³` is below the Percus–Yevick value `76`. -/
theorem hardSphere_cubic_coefficient_lt : 256 * hardSphereFourthVirialRatio < 76 := by
  sorry

end Coelestis.SoftMatter
