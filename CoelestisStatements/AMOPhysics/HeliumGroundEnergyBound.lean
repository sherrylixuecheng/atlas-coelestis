import CoelestisStatements.AMOPhysics.HeliumElectronRepulsion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# AM-56 · Variational upper bound for the helium-like ground energy, derived (statement)

**What changes against AM-56.** AM-56.3 (`helium_ground_energy_le`) assumes the variational
principle as the hypothesis `hVariational : ∀ ζ > 0, E₀ ≤ ζ² − 2Zζ + (5/8)ζ`, and the trial
energy itself was a model input. `HeliumHydrogenicIntegrals` and `HeliumElectronRepulsion`
evaluate the three one-orbital integrals. Here the six-dimensional product-state expectation is
reduced to those integrals (Fubini/Tonelli on `ℝ³ × ℝ³`), and `hVariational` is derived for the
variational ground energy of the two-electron Hamiltonian.

**Setting.** Configuration space `ℝ³ × ℝ³` (electron positions `x`, `y`) with Lebesgue measure,
Hartree units, nonrelativistic, infinite nuclear mass at the origin, nuclear charge `Z`. Spin is
not modelled; real spatial wave functions, no symmetry constraint (the trial state is symmetric).
The energy functional of `H = −½Δₓ − ½Δ_y − Z/|x| − Z/|y| + 1/|x − y|` is
`ℰ_Z(Ψ) = ∫ ½(|∇ₓΨ|² + |∇_yΨ|²) − Z ∫ Ψ²/|x| − Z ∫ Ψ²/|y| + ∫ Ψ²/|x − y|`,
with the kinetic term in quadratic-form (gradient) form and partial gradients taken as Fréchet
derivatives. The admissible class is: Lipschitz, `∫ Ψ² = 1`, and all four integrands integrable.
Lipschitz functions with square-integrable gradient lie in `H¹(ℝ⁶)`, where the a.e. Fréchet
gradient (Rademacher) is the weak gradient, so `ℰ_Z` is the true quadratic form on this class; the
class contains `C_c^∞(ℝ⁶)`. The ground energy is the variational infimum
`E₀(Z) = inf { ℰ_Z(Ψ) : Ψ admissible }`, taken in `EReal` (so no boundedness below is assumed).

**Results.**
* `hydrogenicProduct_admissible`: `Ψ_ζ(x, y) = ψ_ζ(x) ψ_ζ(y)` is admissible for `ζ > 0`.
* `heliumEnergy_hydrogenicProduct`: `ℰ_Z(Ψ_ζ) = ζ² − 2Zζ + (5/8)ζ` (the AM-56 model energy).
* `heliumGroundEnergy_le_trial`: `E₀(Z) ≤ ζ² − 2Zζ + (5/8)ζ` for every `ζ > 0`.
* `heliumGroundEnergy_le`: for `Z > 5/16`, `E₀(Z) ≤ −(Z − 5/16)²`;
  `helium_groundEnergy_le_derived`: for helium, `E₀(2) ≤ −729/256` Hartree.
* `helium_variational_hypothesis`: every real `E₀ ≤ E₀(2)` satisfies AM-56.3's hypothesis
  `hVariational`, so `helium_ground_energy_le` applies without assuming it.

**Proof sketch.** The partial gradients of the product are `ψ(y)∇ψ(x)` and `ψ(x)∇ψ(y)` (at the
nucleus both sides are `0`). Each one-electron term factorizes (`integral_prod_mul`) into a
one-orbital integral times the normalization `1`. The repulsion integrand is nonnegative; its
sections are integrable because the 1s potential is finite and positive off the nucleus, and the
iterated integral `5ζ/8` is finite, so Fubini applies. `ψ_ζ` is bounded and Lipschitz
(`1 − e^{−u} ≤ u`), hence so is the product.

**Not covered.** The identification of `E₀(Z)` with the bottom of the spectrum of the self-adjoint
(Friedrichs) Hamiltonian on `L²(ℝ⁶)` (the operator form of the Rayleigh–Ritz principle), and the
density of `C_c^∞` in this form domain; boundedness of `E₀(Z)` from below (stability, Kato);
spin and the Pauli principle; nuclear motion; relativistic corrections; Hylleraas expansions.

Catalogue id: AM-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Kinetic energy density `½(|∇ₓΨ|² + |∇_yΨ|²)` of a two-electron wave function on
`ℝ³ × ℝ³`, with the partial gradients taken as Fréchet derivatives in each electron position. -/
noncomputable def twoElectronKineticDensity
    (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / 2 * (‖fderiv ℝ (fun x => Ψ (x, p.2)) p.1‖ ^ 2 + ‖fderiv ℝ (fun y => Ψ (p.1, y)) p.2‖ ^ 2)

/-- Energy functional (quadratic form) of the helium-like Hamiltonian
`−½Δₓ − ½Δ_y − Z/|x| − Z/|y| + 1/|x − y|` (Hartree units, nucleus fixed at the origin). -/
noncomputable def heliumEnergy (Z : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ p, twoElectronKineticDensity Ψ p) - Z * (∫ p, Ψ p ^ 2 / ‖p.1‖) -
    Z * (∫ p, Ψ p ^ 2 / ‖p.2‖) + ∫ p, Ψ p ^ 2 / ‖p.1 - p.2‖

/-- Admissible trial states: Lipschitz, normalized, with integrable kinetic, nuclear and
repulsion densities. -/
def HeliumAdmissible (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∃ K, LipschitzWith K Ψ) ∧ ∫ p, Ψ p ^ 2 = 1 ∧ Integrable (twoElectronKineticDensity Ψ) ∧
    Integrable (fun p => Ψ p ^ 2 / ‖p.1‖) ∧ Integrable (fun p => Ψ p ^ 2 / ‖p.2‖) ∧
    Integrable (fun p => Ψ p ^ 2 / ‖p.1 - p.2‖)

/-- Variational ground energy `inf ℰ_Z(Ψ)` over admissible states, in `EReal`. -/
noncomputable def heliumGroundEnergy (Z : ℝ) : EReal :=
  ⨅ (Ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (_ : HeliumAdmissible Ψ),
    (heliumEnergy Z Ψ : EReal)

/-- Product trial state `Ψ_ζ(x, y) = ψ_ζ(x) ψ_ζ(y)` of two hydrogenic 1s orbitals. -/
noncomputable def hydrogenicProduct (ζ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hydrogenic1s ζ p.1 * hydrogenic1s ζ p.2

/-- The product state is Lipschitz. -/
theorem hydrogenicProduct_lipschitz (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ K, LipschitzWith K (hydrogenicProduct ζ) := by
  sorry

/-- Normalization of the product state: `∫ Ψ_ζ² = 1`. -/
theorem hydrogenicProduct_normalized (ζ : ℝ) (hζ : 0 < ζ) :
    ∫ p, hydrogenicProduct ζ p ^ 2 = 1 := by
  sorry

/-- **The product state is admissible** for `ζ > 0`. -/
theorem hydrogenicProduct_admissible (ζ : ℝ) (hζ : 0 < ζ) :
    HeliumAdmissible (hydrogenicProduct ζ) := by
  sorry

/-- **Six-dimensional reduction.** The energy of the product state equals the AM-56 model
energy `ζ² − 2Zζ + (5/8)ζ`. -/
theorem heliumEnergy_hydrogenicProduct (Z ζ : ℝ) (hζ : 0 < ζ) :
    heliumEnergy Z (hydrogenicProduct ζ) = heliumTrialEnergy Z ζ := by
  sorry

/-- **Variational bound (Rayleigh–Ritz, quadratic-form version).** For every `ζ > 0` the
ground energy is at most the trial energy `ζ² − 2Zζ + (5/8)ζ`. -/
theorem heliumGroundEnergy_le_trial (Z ζ : ℝ) (hζ : 0 < ζ) :
    heliumGroundEnergy Z ≤ (heliumTrialEnergy Z ζ : EReal) := by
  sorry

/-- **Effective-charge bound.** For `Z > 5/16`, `E₀(Z) ≤ −(Z − 5/16)²`. -/
theorem heliumGroundEnergy_le (Z : ℝ) (hZ : 5 / 16 < Z) :
    heliumGroundEnergy Z ≤ ((-(Z - 5 / 16) ^ 2 : ℝ) : EReal) := by
  sorry

/-- **Helium.** `E₀(2) ≤ −729/256` Hartree. -/
theorem helium_groundEnergy_le_derived :
    heliumGroundEnergy 2 ≤ ((-(729 / 256) : ℝ) : EReal) := by
  sorry

/-- **AM-56.3's hypothesis, discharged.** Any real `E₀` not above the variational ground
energy of helium satisfies `hVariational`, so `helium_ground_energy_le` gives
`E₀ ≤ −729/256`. -/
theorem helium_variational_hypothesis {E₀ : ℝ} (hE₀ : (E₀ : EReal) ≤ heliumGroundEnergy 2) :
    ∀ ζ, 0 < ζ → E₀ ≤ heliumTrialEnergy 2 ζ := by
  sorry

/-- `E₀ ≤ −729/256` for every real `E₀ ≤ E₀(2)`, through AM-56.3. -/
theorem helium_ground_energy_le_of_variational {E₀ : ℝ}
    (hE₀ : (E₀ : EReal) ≤ heliumGroundEnergy 2) : E₀ ≤ -(729 / 256) := by
  sorry

end Coelestis.AMOPhysics
