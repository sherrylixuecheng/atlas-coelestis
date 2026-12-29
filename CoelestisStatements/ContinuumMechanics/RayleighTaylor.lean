import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

open Filter
open scoped Topology

/-!
# Rayleigh–Taylor normal modes (FL-18)

For two inviscid incompressible fluids in unbounded half-spaces with no surface
tension, use a planar interface mode with real growth exponent σ, horizontal
wavenumber k > 0, and unit displacement amplitude. The decaying harmonic velocity
potentials below and above the interface have normal derivatives k a and -k b.
The kinematic conditions identify each with σ. Linear Bernoulli with downward
gravity g gives continuity of ρ(σ φ + g) at the displaced interface.
Eliminating the two potential amplitudes gives the squared growth rate.
The modal conditions are supplied explicitly.
-/

namespace Coelestis.ContinuumMechanics

/-- The kinematic and dynamic interface equations give the Atwood growth rate. -/
theorem rayleigh_taylor_growth_sq_iff {ρl ρu g k σ : ℝ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k) :
    (∃ a b : ℝ, k * a = σ ∧ -k * b = σ ∧
      ρl * (σ * a + g) = ρu * (σ * b + g)) ↔
    σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k := by
  sorry


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Normal-mode derivation of the interface equations (FL-18.2)

Two fluids at rest in unbounded half-spaces, the lower one in `z < 0`, with downward
gravity `g` and no surface tension. A normal mode with horizontal wavenumber `k > 0`
and real growth exponent `σ` has perturbation potentials `f(z) · exp(i k x + σ t)`
and interface displacement `exp(i k x + σ t)`. Laplace's equation in the open
half-spaces, boundedness away from the interface, the linearized kinematic condition
`∂_z φ = ∂_t η` and continuity of the linearized pressure `-ρ (∂_t φ + g η)` at
`z = 0` give the modal equations of `rayleigh_taylor_growth_sq_iff`, and hence the
squared growth rate. The derivation is the shared normal-mode lemma
`interface_normal_mode_matching` (FL-19.3) with both stream velocities zero.
Written by Claude Opus 5.5 medium.
-/

/-- Rayleigh–Taylor growth rate derived from linearized potential flow: every bounded
normal mode with real growth exponent `σ` has `σ² = (ρu - ρl)/(ρu + ρl) · g k`. -/
theorem rayleigh_taylor_normal_mode_growth {ρl ρu g k σ : ℝ}
    {φl φu : ℝ → ℝ → ℝ → ℂ} {η : ℝ → ℝ → ℂ} {fl fl' fl'' fu fu' fu'' : ℝ → ℂ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k)
    (hη : ∀ x t, η x t = Complex.exp (Complex.I * k * x + σ * t))
    (hφl : ∀ x z t, φl x z t = fl z * η x t)
    (hφu : ∀ x z t, φu x z t = fu z * η x t)
    (hfl : ∀ z ≤ 0, HasDerivAt fl (fl' z) z) (hfl' : ∀ z ≤ 0, HasDerivAt fl' (fl'' z) z)
    (hfu : ∀ z ≥ 0, HasDerivAt fu (fu' z) z) (hfu' : ∀ z ≥ 0, HasDerivAt fu' (fu'' z) z)
    (hlapl : ∀ x z t, z < 0 →
      deriv (fun y => deriv (fun y' => φl y' z t) y) x +
        deriv (fun w => deriv (fun w' => φl x w' t) w) z = 0)
    (hlapu : ∀ x z t, 0 < z →
      deriv (fun y => deriv (fun y' => φu y' z t) y) x +
        deriv (fun w => deriv (fun w' => φu x w' t) w) z = 0)
    (hbddl : ∀ x t, ∃ C, ∀ z ≤ 0, ‖φl x z t‖ ≤ C)
    (hbddu : ∀ x t, ∃ C, ∀ z ≥ 0, ‖φu x z t‖ ≤ C)
    (hkinl : ∀ x t, deriv (fun w => φl x w t) 0 = deriv (fun s => η x s) t)
    (hkinu : ∀ x t, deriv (fun w => φu x w t) 0 = deriv (fun s => η x s) t)
    (hbern : ∀ x t,
      (ρl : ℂ) * (deriv (fun s => φl x 0 s) t + g * η x t) =
      (ρu : ℂ) * (deriv (fun s => φu x 0 s) t + g * η x t)) :
    σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k := by
  sorry

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-18.2: the interface equations from the linearized potential-flow normal mode

Coordinates (x, z), with z vertical; the lower fluid (density ρl) fills z < 0 and the
upper fluid (density ρu) fills z > 0, and gravity g points down. The interface is
η = e^{σt} cos(kx). The perturbation potentials are A e^{kz} η below and B e^{−kz} η above.
They are harmonic and decay away from the interface. The linearized kinematic condition
∂zφ = ∂tη at z = 0 and the linearized Bernoulli condition, continuity of the pressure
−ρ(∂tφ + g η) at z = 0, are imposed for all x and t. They hold for some amplitudes
exactly when σ² = (ρu − ρl)/(ρu + ρl) g k. -/

/-- Interface displacement e^{σt} cos(kx) of the Rayleigh–Taylor normal mode. -/
noncomputable def rtInterface (k σ x t : ℝ) : ℝ := Real.exp (σ * t) * Real.cos (k * x)

/-- Perturbation potential A e^{kz} η of the lower fluid (z < 0). -/
noncomputable def rtLowerPotential (A k σ x z t : ℝ) : ℝ :=
  A * Real.exp (k * z) * rtInterface k σ x t

/-- Perturbation potential B e^{−kz} η of the upper fluid (z > 0). -/
noncomputable def rtUpperPotential (B k σ x z t : ℝ) : ℝ :=
  B * Real.exp (-(k * z)) * rtInterface k σ x t

/-- Rayleigh–Taylor normal mode: harmonic decaying potentials. The linearized kinematic
and pressure conditions at the interface hold for some amplitudes iff the Atwood
growth law σ² = (ρu − ρl)/(ρu + ρl) g k holds. -/
theorem rayleigh_taylor_normal_mode {ρl ρu g k σ : ℝ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k) :
    (∀ A x z t, deriv (deriv (fun x' => rtLowerPotential A k σ x' z t)) x +
        deriv (deriv (fun z' => rtLowerPotential A k σ x z' t)) z = 0) ∧
    (∀ B x z t, deriv (deriv (fun x' => rtUpperPotential B k σ x' z t)) x +
        deriv (deriv (fun z' => rtUpperPotential B k σ x z' t)) z = 0) ∧
    (∀ A x t, Tendsto (fun z => rtLowerPotential A k σ x z t) atBot (𝓝 0)) ∧
    (∀ B x t, Tendsto (fun z => rtUpperPotential B k σ x z t) atTop (𝓝 0)) ∧
    ((∃ A B : ℝ,
      (∀ x t, deriv (fun z => rtLowerPotential A k σ x z t) 0 =
        deriv (fun t' => rtInterface k σ x t') t) ∧
      (∀ x t, deriv (fun z => rtUpperPotential B k σ x z t) 0 =
        deriv (fun t' => rtInterface k σ x t') t) ∧
      (∀ x t, ρl * (deriv (fun t' => rtLowerPotential A k σ x 0 t') t + g * rtInterface k σ x t) =
        ρu * (deriv (fun t' => rtUpperPotential B k σ x 0 t') t + g * rtInterface k σ x t))) ↔
      σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k) := by
  sorry

end Coelestis.ContinuumMechanics
