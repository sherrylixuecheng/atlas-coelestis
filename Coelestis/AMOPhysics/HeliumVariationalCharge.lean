import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# AM-56 · Variational effective nuclear charge of helium-like atoms

Theory: for a two-electron atom of nuclear charge `Z` (helium for `Z = 2`), the trial state is a
product of two hydrogenic 1s orbitals with an adjustable charge `ζ` (the effective nuclear
charge). The standard evaluation of the expectation value of the nonrelativistic Hamiltonian with
infinite nuclear mass gives, in Hartree units,
`E(ζ) = ζ² - 2 Z ζ + (5/8) ζ`
(kinetic `ζ²`, nuclear attraction `-2Zζ`, electron repulsion `(5/8)ζ`).

Setting and assumptions: this expression is taken as the model (`heliumTrialEnergy`); the
integrals behind it are not derived here. The minimization is over all real `ζ`; the minimizer
`Z - 5/16` is positive whenever `Z > 5/16`, so it is also the minimizer over admissible
(positive) charges.
Version: one-parameter hydrogenic-product trial function (Kellogg/Hylleraas screening estimate).
Results: the unique minimizer is `ζ = Z - 5/16` with minimum `-(Z - 5/16)²`; for helium
`ζ = 27/16` and `E = -729/256` Hartree. If the exact ground energy is bounded above by every
trial energy (the variational principle, a hypothesis here), it is at most `-729/256`.
Proof sketch: complete the square, `E(ζ) = (ζ - (Z - 5/16))² - (Z - 5/16)²`.
Not covered: the evaluation of the trial integrals, the variational principle itself, nuclear
motion, relativistic corrections, better trial functions (Hylleraas expansions).
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Model energy `ζ² - 2Zζ + (5/8)ζ` (Hartree) of the hydrogenic-product trial state with
effective charge `ζ` for nuclear charge `Z`. -/
noncomputable def heliumTrialEnergy (Z ζ : ℝ) : ℝ := ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ

/-- Variational optimum: `ζ = Z - 5/16` minimizes the model energy, uniquely, and the minimum
value is `-(Z - 5/16)²`. -/
theorem helium_variational_charge (Z : ℝ) :
    (∀ ζ, heliumTrialEnergy Z (Z - 5 / 16) ≤ heliumTrialEnergy Z ζ) ∧
      (∀ ζ, heliumTrialEnergy Z ζ = heliumTrialEnergy Z (Z - 5 / 16) → ζ = Z - 5 / 16) ∧
      heliumTrialEnergy Z (Z - 5 / 16) = -(Z - 5 / 16) ^ 2 := by
  have hsq : ∀ ζ, heliumTrialEnergy Z ζ = (ζ - (Z - 5 / 16)) ^ 2 - (Z - 5 / 16) ^ 2 := by
    intro ζ; unfold heliumTrialEnergy; ring
  refine ⟨fun ζ => ?_, fun ζ hEq => ?_, ?_⟩
  · rw [hsq, hsq ζ]; nlinarith [sq_nonneg (ζ - (Z - 5 / 16))]
  · rw [hsq, hsq (Z - 5 / 16)] at hEq
    have h0 : (ζ - (Z - 5 / 16)) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    linarith
  · rw [hsq]; ring

/-- Helium (`Z = 2`): the optimal effective charge is `27/16` and the optimal model energy is
`-729/256` Hartree, a lower value than every other trial charge. -/
theorem helium_effective_charge :
    heliumTrialEnergy 2 (27 / 16) = -(729 / 256) ∧
      ∀ ζ, -(729 / 256) ≤ heliumTrialEnergy 2 ζ := by
  obtain ⟨hmin, -, hval⟩ := helium_variational_charge 2
  have h27 : (2 : ℝ) - 5 / 16 = 27 / 16 := by norm_num
  rw [h27] at hmin hval
  have hv : heliumTrialEnergy 2 (27 / 16) = -(729 / 256) := by rw [hval]; norm_num
  exact ⟨hv, fun ζ => hv ▸ hmin ζ⟩

/-- Variational upper bound: if the ground-state energy `E₀` of helium lies below every trial
energy (hypothesis `hVariational`, the Rayleigh–Ritz principle for this trial family), then
`E₀ ≤ -729/256` Hartree. -/
theorem helium_ground_energy_le {E₀ : ℝ}
    (hVariational : ∀ ζ, 0 < ζ → E₀ ≤ heliumTrialEnergy 2 ζ) :
    E₀ ≤ -(729 / 256) :=
  helium_effective_charge.1 ▸ hVariational (27 / 16) (by norm_num)

end Coelestis.AMOPhysics
