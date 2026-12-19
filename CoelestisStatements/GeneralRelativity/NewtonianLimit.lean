import CoelestisStatements.GeneralRelativity.GravitationalWavePolarizations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GR-06 · Newtonian limit of the Einstein equations

Use coordinates `(ct, x, y, z)` with Minkowski signature `(−, +, +, +)` and zero
cosmological constant. At a point, `D a b μ ν` gives the second coordinate derivatives
`∂ₐ∂ᵦ h_μν` of a weak metric perturbation. Time independence sets the entries with a
time derivative to zero. The temporal metric component is normalized by
`h₀₀ = −2 Φ/c²`, supplied at the level of its spatial Hessian. The slow-motion,
negligible-pressure source retains `T₀₀ = ρ c²` and sets the remaining components to zero.

The first-order connection uses the background inverse metric. The first-order Ricci
tensor contracts its derivatives because products of Christoffel symbols are second
order. Its time-time component then equals `ΔΦ/c²`. Taking the Minkowski trace of the
linearized Einstein equations gives `−R = (8πG/c⁴) tr_η T`; substituting in the time-time
equation leaves `R₀₀ = (8πG/c⁴) ρ c²/2`. Thus `ΔΦ = 4πGρ`.

This pointwise result takes the first-order approximation and temporal metric
normalization as physical inputs. It treats second derivatives as arrays, with no
analytic convergence or error estimate for nonlinear solutions, and assumes the
potential normalization rather than deriving it from particle trajectories.
-/

namespace Coelestis.GeneralRelativity

/-- The derivative of the linearized Christoffel symbol at a flat background with diagonal inverse
metric. The input `D a b μ ν` denotes `∂ₐ∂ᵦ h_μν`. -/
noncomputable def linearizedChristoffelDerivative (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a r μ ν : Fin 4) : ℝ :=
  (1 / 2) * eta r r * (D a μ r ν + D a ν r μ - D a r μ ν)

/-- Ricci curvature to first order about the flat metric, in the convention
`R_μν = ∂ᵣ Γʳ_{νμ} − ∂_ν Γʳ_{rμ}` at first order. -/
noncomputable def linearizedRicci (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) : ℝ :=
  ∑ r, (linearizedChristoffelDerivative D r r ν μ -
    linearizedChristoffelDerivative D ν r r μ)

/-- Linearized Einstein tensor at the flat background. Its scalar-curvature term uses the
Minkowski trace of the linearized Ricci tensor. -/
noncomputable def linearizedEinstein (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) : ℝ :=
  linearizedRicci D μ ν - (1 / 2) * eta μ ν * ∑ r, eta r r * linearizedRicci D r r

/-- Leading stress-energy of nonrelativistic matter at rest, in coordinates with `x⁰ = ct`. -/
def newtonianStressEnergy (ρ c : ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 0 then ρ * c ^ 2 else 0

/-- For static data with the Newtonian normalization of the temporal perturbation, the linearized
time-time Ricci component is the spatial Laplacian of the potential divided by `c²`. -/
theorem linearizedRicci_time_time (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (hStatic : ∀ a μ ν, D 0 a μ ν = 0 ∧ D a 0 μ ν = 0)
    (hPotential : ∀ i j, D i.succ j.succ 0 0 = -2 * H i j / c ^ 2) :
    linearizedRicci D 0 0 = Matrix.trace H / c ^ 2 := by
  sorry

/-- The first-order Einstein equations for the static weak field with nonrelativistic matter
give the Newtonian Poisson equation. `H` is the spatial Hessian of the Newtonian potential. -/
theorem poisson_of_linearizedEinstein (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (G c ρ : ℝ) (hc : 0 < c)
    (hStatic : ∀ a μ ν, D 0 a μ ν = 0 ∧ D a 0 μ ν = 0)
    (hPotential : ∀ i j, D i.succ j.succ 0 0 = -2 * H i j / c ^ 2)
    (hEinstein : ∀ μ ν, linearizedEinstein D μ ν =
      (8 * Real.pi * G / c ^ 4) * newtonianStressEnergy ρ c μ ν) :
    Matrix.trace H = 4 * Real.pi * G * ρ := by
  sorry

end Coelestis.GeneralRelativity
