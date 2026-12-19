import CoelestisStatements.AMOPhysics.AutlerTownes
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# AM-19 supplement · Optical dipole potential: red detuning attracts to intensity maxima

**Theory.** A two-level atom in a far- or near-detuned light field acquires the ground-state
light shift `U = lightShift Δ Ω` of AM-19.5 (exact dressed energy
`(−Δ ∓ √(Δ² + Ω²))/2`, `≈ Ω²/(4Δ)` for `|Δ| ≫ |Ω|` by AM-19.6). When the Rabi frequency
varies in space, `Ω² ∝ I(x)`, this shift is the optical dipole potential. For red detuning
(`Δ = ω_L − ω₀ < 0`) it is negative and strictly decreasing in `Ω²`, so the atom is attracted to
intensity maxima; for blue detuning it is positive and increasing, so the atom is repelled. The
dipole force `−dU/dx = Ω Ω'/(2√(Δ² + Ω²))` (red) points up the intensity gradient.

**Setting.** AM-19's rotating-wave conventions: `ħ = 1`, real Rabi frequency `Ω`, detuning
`Δ = ω_L − ω₀`, ground-state shift `lightShift Δ Ω` (`λ₊` for `Δ ≥ 0`, `λ₋` for `Δ < 0`).
A spatial profile is any function `Ω : X → ℝ` (adiabatic following of the dressed ground
state is assumed: the potential is the dressed energy evaluated pointwise).

**Assumptions** (explicit hypotheses): the sign of `Δ`; for the force, differentiability of the
one-dimensional profile at the point.

**Version.** Exact dressed-state potential (not only the perturbative `Ω²/(4Δ)`), real `Ω`, one
spatial coordinate for the force.

**Not covered.** Spontaneous scattering and its heating rate `∝ Ω²Γ/Δ²`, the counter-rotating
(`1/(ω_L + ω₀)`) term of the full dipole potential, multi-level and polarization-dependent
shifts, non-adiabatic motion and the derivation `Ω² ∝ I` from the dipole matrix element.

Catalogue parent AM-19 (extends AM-19.5 and AM-19.6). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- **Sign of the dipole potential.** For a nonzero drive the ground-state light shift is
negative for red detuning and positive for blue detuning. -/
theorem lightShift_sign {Δ Ω : ℝ} (hΩ : Ω ≠ 0) :
    (Δ < 0 → lightShift Δ Ω < 0) ∧ (0 < Δ → 0 < lightShift Δ Ω) := by
  sorry

/-- **Red detuning: deeper potential at higher intensity.** For `Δ < 0`, the light shift is
strictly decreasing in `Ω²`. -/
theorem lightShift_red_strictAnti {Δ Ω₁ Ω₂ : ℝ} (hΔ : Δ < 0) (hI : Ω₁ ^ 2 < Ω₂ ^ 2) :
    lightShift Δ Ω₂ < lightShift Δ Ω₁ := by
  sorry

/-- **Blue detuning: higher potential at higher intensity.** For `Δ > 0`, the light shift is
strictly increasing in `Ω²`. -/
theorem lightShift_blue_strictMono {Δ Ω₁ Ω₂ : ℝ} (hΔ : 0 < Δ) (hI : Ω₁ ^ 2 < Ω₂ ^ 2) :
    lightShift Δ Ω₁ < lightShift Δ Ω₂ := by
  sorry

/-- **Red-detuned dipole trap.** For `Δ < 0` and a spatial Rabi-frequency profile `Ω : X → ℝ`,
a point `x₀` of maximal intensity `Ω(x₀)² ≥ Ω(x)²` is a global minimum of the dipole potential
`x ↦ lightShift Δ (Ω x)`, strict at every point of strictly lower intensity. -/
theorem redDetuned_trap {X : Type*} {Δ : ℝ} (hΔ : Δ < 0) (Ω : X → ℝ) {x₀ : X}
    (hMax : ∀ x, Ω x ^ 2 ≤ Ω x₀ ^ 2) :
    ∀ x, lightShift Δ (Ω x₀) ≤ lightShift Δ (Ω x) ∧
      (Ω x ^ 2 < Ω x₀ ^ 2 → lightShift Δ (Ω x₀) < lightShift Δ (Ω x)) := by
  sorry

/-- **Blue-detuned trap at a dark spot.** For `Δ > 0`, a point of minimal intensity is a global
minimum of the dipole potential, strict at every point of strictly higher intensity. -/
theorem blueDetuned_trap {X : Type*} {Δ : ℝ} (hΔ : 0 < Δ) (Ω : X → ℝ) {x₀ : X}
    (hMin : ∀ x, Ω x₀ ^ 2 ≤ Ω x ^ 2) :
    ∀ x, lightShift Δ (Ω x₀) ≤ lightShift Δ (Ω x) ∧
      (Ω x₀ ^ 2 < Ω x ^ 2 → lightShift Δ (Ω x₀) < lightShift Δ (Ω x)) := by
  sorry

/-- **Dipole force, red detuning.** For `Δ < 0` and a profile `Ω : ℝ → ℝ` with derivative `Ω'`
at `x`, the potential `U(y) = lightShift Δ (Ω y)` has derivative
`−Ω(x) Ω' / (2√(Δ² + Ω(x)²))`; the force `−U'` thus has the sign of `d(Ω²)/dx = 2 Ω Ω'`. -/
theorem redDetuned_force {Δ : ℝ} (hΔ : Δ < 0) {Ω : ℝ → ℝ} {Ω' x : ℝ}
    (hDeriv : HasDerivAt Ω Ω' x) :
    HasDerivAt (fun y => lightShift Δ (Ω y))
      (-(Ω x * Ω') / (2 * √(Δ ^ 2 + Ω x ^ 2))) x := by
  sorry

end Coelestis.AMOPhysics
