import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

open Filter
open scoped Topology

/-!
# Kelvin–Helmholtz vortex-sheet dispersion (FL-19)

For two uniform horizontal streams in unbounded half-spaces with positive
densities, no gravity and no surface tension, use a single Fourier mode with
spatial dependence exp(ikx), time dependence exp(λt) and unit interface amplitude.
The decaying harmonic potentials below and above have normal derivatives k a and
-k b at the interface. The kinematic condition in each stream equates this to
λ + ikU. Linear Bernoulli requires equality of the density-weighted advective
derivatives of the two potentials. Elimination gives the complex dispersion
relation and completing its square identifies the growth term.
-/

namespace Coelestis.ContinuumMechanics

/-- Exact equivalence between the modal interface equations and the dispersion relation. -/
theorem kelvin_helmholtz_dispersion_iff {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    (hk : 0 < k) :
    (∃ a b : ℂ,
      (k : ℂ) * a = lam + Complex.I * (k * Ul : ℝ) ∧
      -(k : ℂ) * b = lam + Complex.I * (k * Uu : ℝ) ∧
      (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) * a =
        (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) * b) ↔
    (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0 := by
  sorry

/-- In the density-weighted moving frame, the squared growth exponent is real,
positive for unequal stream velocities when both densities and the wavenumber are positive. -/
theorem kelvin_helmholtz_dispersion_completed_square {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    (hl : 0 < ρl) (hu : 0 < ρu) :
    ((ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0) ↔
    (lam + Complex.I * (k * ((ρl * Ul + ρu * Uu) / (ρl + ρu)) : ℝ)) ^ 2 =
      ((ρl * ρu * (k * (Ul - Uu)) ^ 2 / (ρl + ρu) ^ 2 : ℝ) : ℂ) := by
  sorry


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Normal-mode derivation of the interface equations (FL-19.3, FL-19.4)

Each half-space carries a perturbation potential of normal-mode form
`φ(x, z, t) = f(z) · exp(i k x + λ t)` and the interface displacement is
`η(x, t) = exp(i k x + λ t)`. Laplace's equation in the open half-spaces turns into
`f'' = k² f`; boundedness away from the interface leaves only the decaying
solutions `a e^{k z}` below and `b e^{-k z}` above. The linearized kinematic
condition `∂_z φ = ∂_t η + U ∂_x η` and continuity of the linearized pressure
`-ρ (∂_t φ + U ∂_x φ + g η)` at `z = 0` then give the modal equations used above.
The profiles are assumed twice differentiable up to the interface.
Written by Claude Opus 5.5 medium.
-/

/-- **Shared normal-mode lemma.** Linearized potential flow in two unbounded half-spaces
with uniform streams `Ul` (below) and `Uu` (above), downward gravity `g`, no surface
tension, and a normal mode with horizontal wavenumber `k > 0` and complex time
exponent `λ`. Laplace's equation in the open half-spaces, boundedness of the potentials
away from the interface, the linearized kinematic conditions and continuity of the
linearized pressure at `z = 0` force decaying profiles `a e^{k z}`, `b e^{-k z}` and the
modal interface equations. -/
theorem interface_normal_mode_matching {ρl ρu g k Ul Uu : ℝ} {lam : ℂ}
    {φl φu : ℝ → ℝ → ℝ → ℂ} {η : ℝ → ℝ → ℂ} {fl fl' fl'' fu fu' fu'' : ℝ → ℂ}
    (hk : 0 < k)
    (hη : ∀ x t, η x t = Complex.exp (Complex.I * k * x + lam * t))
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
    (hkinl : ∀ x t, deriv (fun w => φl x w t) 0 =
      deriv (fun s => η x s) t + Ul * deriv (fun y => η y t) x)
    (hkinu : ∀ x t, deriv (fun w => φu x w t) 0 =
      deriv (fun s => η x s) t + Uu * deriv (fun y => η y t) x)
    (hbern : ∀ x t,
      (ρl : ℂ) * (deriv (fun s => φl x 0 s) t + Ul * deriv (fun y => φl y 0 t) x +
        g * η x t) =
      (ρu : ℂ) * (deriv (fun s => φu x 0 s) t + Uu * deriv (fun y => φu y 0 t) x +
        g * η x t)) :
    ∃ a b : ℂ, (∀ z ≤ 0, fl z = a * Complex.exp (k * z)) ∧
      (∀ z ≥ 0, fu z = b * Complex.exp (-(k * z))) ∧
      (k : ℂ) * a = lam + Complex.I * (k * Ul : ℝ) ∧
      -(k : ℂ) * b = lam + Complex.I * (k * Uu : ℝ) ∧
      (ρl : ℂ) * ((lam + Complex.I * (k * Ul : ℝ)) * a + g) =
        (ρu : ℂ) * ((lam + Complex.I * (k * Uu : ℝ)) * b + g) := by
  sorry

/-- Kelvin–Helmholtz instability derived from linearized potential flow: under the
hypotheses of `interface_normal_mode_matching` without gravity, every bounded normal
mode satisfies the vortex-sheet dispersion relation. -/
theorem kelvin_helmholtz_normal_mode_dispersion {ρl ρu k Ul Uu : ℝ} {lam : ℂ}
    {φl φu : ℝ → ℝ → ℝ → ℂ} {η : ℝ → ℝ → ℂ} {fl fl' fl'' fu fu' fu'' : ℝ → ℂ}
    (hk : 0 < k)
    (hη : ∀ x t, η x t = Complex.exp (Complex.I * k * x + lam * t))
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
    (hkinl : ∀ x t, deriv (fun w => φl x w t) 0 =
      deriv (fun s => η x s) t + Ul * deriv (fun y => η y t) x)
    (hkinu : ∀ x t, deriv (fun w => φu x w t) 0 =
      deriv (fun s => η x s) t + Uu * deriv (fun y => η y t) x)
    (hbern : ∀ x t,
      (ρl : ℂ) * (deriv (fun s => φl x 0 s) t + Ul * deriv (fun y => φl y 0 t) x) =
      (ρu : ℂ) * (deriv (fun s => φu x 0 s) t + Uu * deriv (fun y => φu y 0 t) x)) :
    (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
      (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0 := by
  sorry

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-19.3: the vortex-sheet matching from the linearized potential-flow normal mode

Coordinates (x, z); the lower stream (density ρl, velocity Ul) fills z < 0 and the upper
stream (ρu, Uu) fills z > 0; no gravity, no surface tension. Complex normal mode: the
interface is η = exp(λt + ikx), and the perturbation potentials are a e^{kz} η below and
b e^{−kz} η above. They are harmonic and decay away from the sheet. The linearized
kinematic condition ∂zφ = (∂t + U∂x)η at z = 0 holds in each stream, and the linearized
Bernoulli condition, continuity of the pressure −ρ(∂t + U∂x)φ at z = 0, holds for all
x and t. These hold for some amplitudes exactly when the dispersion relation
ρl (λ + ikUl)² + ρu (λ + ikUu)² = 0 holds. -/

/-- Interface displacement exp(λt + ikx) of the Kelvin–Helmholtz normal mode. -/
noncomputable def khInterface (k : ℝ) (lam : ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (lam * t + Complex.I * (k * x : ℝ))

/-- Perturbation potential a e^{kz} η of the lower stream (z < 0). -/
noncomputable def khLowerPotential (a : ℂ) (k : ℝ) (lam : ℂ) (x z t : ℝ) : ℂ :=
  a * (Real.exp (k * z) : ℂ) * khInterface k lam x t

/-- Perturbation potential b e^{−kz} η of the upper stream (z > 0). -/
noncomputable def khUpperPotential (b : ℂ) (k : ℝ) (lam : ℂ) (x z t : ℝ) : ℂ :=
  b * (Real.exp (-(k * z)) : ℂ) * khInterface k lam x t

/-- Kelvin–Helmholtz normal mode: the potentials are harmonic and decaying. The linearized
kinematic and pressure conditions at the vortex sheet hold for some amplitudes iff the
dispersion relation holds. -/
theorem kelvin_helmholtz_normal_mode {ρl ρu k Ul Uu : ℝ} {lam : ℂ} (hk : 0 < k) :
    (∀ a x z t, deriv (deriv (fun x' => khLowerPotential a k lam x' z t)) x +
        deriv (deriv (fun z' => khLowerPotential a k lam x z' t)) z = 0) ∧
    (∀ b x z t, deriv (deriv (fun x' => khUpperPotential b k lam x' z t)) x +
        deriv (deriv (fun z' => khUpperPotential b k lam x z' t)) z = 0) ∧
    (∀ a x t, Tendsto (fun z => khLowerPotential a k lam x z t) atBot (𝓝 0)) ∧
    (∀ b x t, Tendsto (fun z => khUpperPotential b k lam x z t) atTop (𝓝 0)) ∧
    ((∃ a b : ℂ,
      (∀ x t, deriv (fun z => khLowerPotential a k lam x z t) 0 =
        deriv (fun t' => khInterface k lam x t') t +
          (Ul : ℂ) * deriv (fun x' => khInterface k lam x' t) x) ∧
      (∀ x t, deriv (fun z => khUpperPotential b k lam x z t) 0 =
        deriv (fun t' => khInterface k lam x t') t +
          (Uu : ℂ) * deriv (fun x' => khInterface k lam x' t) x) ∧
      (∀ x t, (ρl : ℂ) * (deriv (fun t' => khLowerPotential a k lam x 0 t') t +
          (Ul : ℂ) * deriv (fun x' => khLowerPotential a k lam x' 0 t) x) =
        (ρu : ℂ) * (deriv (fun t' => khUpperPotential b k lam x 0 t') t +
          (Uu : ℂ) * deriv (fun x' => khUpperPotential b k lam x' 0 t) x))) ↔
      (ρl : ℂ) * (lam + Complex.I * (k * Ul : ℝ)) ^ 2 +
        (ρu : ℂ) * (lam + Complex.I * (k * Uu : ℝ)) ^ 2 = 0) := by
  sorry

end Coelestis.ContinuumMechanics
