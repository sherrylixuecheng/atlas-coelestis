import CoelestisStatements.Elasticity.KelvinExactTraction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# EA-21 · Kelvin Lamé stress and punctured-domain weak balance

The Lamé stress is formed from Fréchet derivatives of the actual Kelvin
displacement in three-dimensional Euclidean space. Its radial trace agrees
with the previously computed traction. Off the pole, the stress row has
zero divergence under the Lamé relation. Consequently the stress integrates
to zero against the arbitrary gradient of a compactly supported C¹ test
whose support avoids the pole.

The two-boundary formula for general tests on a sharp annulus
requires a separate limiting argument with cutoffs at both radii.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => ({0}ᶜ : Set E₃)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

/-- Cartesian Lamé stress computed from Fréchet derivatives of the Kelvin displacement. -/
noncomputable def kelvinFrechetStress (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (x : E₃) (i j : Fin 3) : ℝ :=
  let D (k l : Fin 3) := fderiv ℝ
    (fun y : E₃ => kelvinDisplacement μ ν F (fun p => y p) k) x (e₃ l)
  (lam * delta i j) * (∑ k, D k k) + μ * (D i j + D j i)

/-- Contracting the Fréchet-defined Lamé stress with the outward sphere normal
gives the Kelvin traction. -/
theorem kelvin_frechet_stress_radial_trace (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hr : 0 < r) (n : sphere (0 : E₃) 1) (i : Fin 3) :
    (∑ j, kelvinFrechetStress μ lam ν F (r • n.val) i j * n.val j) =
      kelvinSphereTraction μ lam ν r F (fun j => n.val j) i := by
  sorry

/-- The divergence of each Kelvin stress row vanishes at each nonzero point. -/
theorem kelvin_frechet_stress_divergence (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (x : E₃) (hx : x ≠ 0) (i : Fin 3) :
    (∑ j, fderiv ℝ (fun y : E₃ => kelvinFrechetStress μ lam ν F y i j) x (e₃ j)) = 0 := by
  sorry

/-- Weak balance for arbitrary compactly supported C¹ scalar tests off the pole. -/
theorem kelvin_punctured_stress_weak_balance (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcompact : HasCompactSupport φ) (haway : (0 : E₃) ∉ tsupport φ) (i : Fin 3) :
    (∫ x : E₃, ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) = 0 := by
  sorry

end Coelestis.Elasticity
