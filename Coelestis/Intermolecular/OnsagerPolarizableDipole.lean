import Coelestis.Intermolecular.OnsagerReactionField

/-!
# Onsager reaction field of a polarizable point dipole: the `1/(1 − fα)` factor (IM-09)

**Theory.** In Onsager's spherical-cavity model the reaction field is proportional to the total
dipole of the solute, `R = f μ` with the reaction-field factor
`f = 2(ε − 1)/((2ε + 1) 4π ε₀ a³)` (IM-09.1). If the solute has a permanent dipole `μ₀` and an
isotropic polarizability `α`, its total dipole in the cavity is determined self-consistently by
`μ = μ₀ + α R = μ₀ + α f μ`, hence `μ = μ₀/(1 − fα)` and `R = f μ₀/(1 − fα)`. The reaction-field
energy `−½ μ₀ R` of the permanent dipole in this field is `−½ f μ₀²/(1 − fα)`.

**Setting and assumptions.** As in IM-09: dipole along `z` at the centre of a vacuum sphere of
radius `a > 0` in a dielectric of relative permittivity `ε`, vacuum permittivity `ε₀ > 0`. The
solute is a point dipole with permanent moment `μ₀` and real (isotropic, linear) polarizability
`α`. The self-consistency equation `μ = μ₀ + α R(μ)` with IM-09's reaction field `R(μ)` is the
modelling input; the non-resonance condition `fα ≠ 1` is an explicit hypothesis; the physical
regime `0 ≤ fα < 1` is a hypothesis where used.

**Version.** Scalar, static, linear polarizability; the energy is reported as `−½ μ₀ R` evaluated
at the self-consistent reaction field (the convention in which the polarization work of the
solute is included; IM-09.13 proves the split `−½ μ₀ R* = −½ μ* R* + ½ α R*²`). That this is the
free energy of solvation is not derived here.

**Proof sketch.** `onsagerReactionCoeff μ = f μ` by algebra; the self-consistency equation is
linear in `μ` with coefficient `1 − fα`; the rest is field arithmetic.

**Not covered.** Anisotropic polarizability tensors; frequency dependence; non-spherical
cavities; the Onsager dielectric-constant formula of a polar liquid; a derivation of the energy
as a thermodynamic free energy.

Catalogue id: IM-09 (proposed IM-09.8–IM-09.13). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Intermolecular

/-- Onsager reaction-field factor `f = 2(ε − 1)/((2ε + 1) 4π ε₀ a³)`, so that `R = f μ`. -/
noncomputable def onsagerFactor (ε₀ ε a : ℝ) : ℝ :=
  2 * (ε - 1) / ((2 * ε + 1) * (4 * π * ε₀ * a ^ 3))

/-- **Reaction field is linear in the dipole.** IM-09's reaction-field coefficient is
`R = f μ`. -/
theorem onsagerReactionCoeff_eq_factor_mul (μ ε₀ ε a : ℝ) :
    onsagerReactionCoeff μ ε₀ ε a = onsagerFactor ε₀ ε a * μ := by
  unfold onsagerReactionCoeff onsagerFactor
  ring

/-- The reaction-field factor is positive in a medium with `ε > 1`. -/
theorem onsagerFactor_pos {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 < ε) (ha : 0 < a) :
    0 < onsagerFactor ε₀ ε a := by
  unfold onsagerFactor
  have hpi := pi_pos
  apply div_pos (by linarith)
  have h2ε : 0 < 2 * ε + 1 := by linarith
  exact mul_pos h2ε (by positivity)

/-- **Self-consistent dipole (Onsager's `1/(1 − fα)` factor).** Away from the resonance
`fα = 1`, the total dipole `μ` of a polarizable solute satisfies `μ = μ₀ + α R(μ)` exactly when
`μ = μ₀/(1 − fα)`. -/
theorem onsager_polarizable_selfConsistent_iff (μ₀ α μ ε₀ ε a : ℝ)
    (hRes : onsagerFactor ε₀ ε a * α ≠ 1) :
    μ = μ₀ + α * onsagerReactionCoeff μ ε₀ ε a ↔
      μ = μ₀ / (1 - onsagerFactor ε₀ ε a * α) := by
  have hden : 1 - onsagerFactor ε₀ ε a * α ≠ 0 := sub_ne_zero.mpr hRes.symm
  rw [onsagerReactionCoeff_eq_factor_mul, eq_div_iff hden]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Self-consistent reaction field.** At the self-consistent dipole the reaction field is
`R = f μ₀/(1 − fα)`. -/
theorem onsager_polarizable_reactionField (μ₀ α ε₀ ε a : ℝ) :
    onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a =
      onsagerFactor ε₀ ε a * μ₀ / (1 - onsagerFactor ε₀ ε a * α) := by
  rw [onsagerReactionCoeff_eq_factor_mul, mul_div_assoc]

/-- **Reaction-field energy of a polarizable dipole.** The energy `−½ μ₀ R` of the permanent
dipole in the self-consistent reaction field is `−½ f μ₀²/(1 − fα)`; at `α = 0` it is IM-09.2's
`−½ f μ₀²`. -/
theorem onsager_polarizable_energy (μ₀ α ε₀ ε a : ℝ) :
    reactionFieldEnergy μ₀ (onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a) =
      -(1 / 2) * onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α) ∧
    reactionFieldEnergy μ₀ (onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * 0)) ε₀ ε a) =
      reactionFieldEnergy μ₀ (onsagerReactionCoeff μ₀ ε₀ ε a) := by
  constructor
  · rw [onsager_polarizable_reactionField]
    unfold reactionFieldEnergy
    ring
  · rw [mul_zero, sub_zero, div_one]

/-- **Polarization work split (IM-09.13).** Away from the resonance `fα = 1`, the energy
`−½ μ₀ R*` of the permanent dipole in the self-consistent reaction field `R*` equals the
interaction energy `−½ μ* R*` of the total dipole plus the solute's polarization work `½ α R*²`.
So the convention `−½ μ₀ R*` is the solvation energy with that work included. -/
theorem onsager_polarizable_energy_work_split (μ₀ α ε₀ ε a : ℝ)
    (hRes : onsagerFactor ε₀ ε a * α ≠ 1) :
    reactionFieldEnergy μ₀ (onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a) =
      -(1 / 2) * (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) *
          onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a +
        (1 / 2) * α *
          onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a ^ 2 := by
  have hden : 1 - onsagerFactor ε₀ ε a * α ≠ 0 := sub_ne_zero.mpr hRes.symm
  rw [onsagerReactionCoeff_eq_factor_mul]
  unfold reactionFieldEnergy
  field_simp
  ring

/-- **Enhancement and stabilization in the physical regime.** For `ε > 1` and `0 ≤ fα < 1`, the
self-consistent dipole is at least as large as the permanent one, and for `μ₀ ≠ 0` the
reaction-field energy is strictly negative and at least as low as for the non-polarizable
dipole. -/
theorem onsager_polarizable_enhancement (μ₀ α : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 < ε)
    (ha : 0 < a) (hα : 0 ≤ α) (hSub : onsagerFactor ε₀ ε a * α < 1) (hμ : μ₀ ≠ 0) :
    |μ₀| ≤ |μ₀ / (1 - onsagerFactor ε₀ ε a * α)| ∧
    reactionFieldEnergy μ₀
        (onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a) ≤
      reactionFieldEnergy μ₀ (onsagerReactionCoeff μ₀ ε₀ ε a) ∧
    reactionFieldEnergy μ₀
        (onsagerReactionCoeff (μ₀ / (1 - onsagerFactor ε₀ ε a * α)) ε₀ ε a) < 0 := by
  have hf := onsagerFactor_pos hε₀ hε ha
  have hfα : 0 ≤ onsagerFactor ε₀ ε a * α := mul_nonneg hf.le hα
  have hd : 0 < 1 - onsagerFactor ε₀ ε a * α := by linarith
  have hμ2 : 0 < μ₀ ^ 2 := even_two.pow_pos hμ
  have hE := (onsager_polarizable_energy μ₀ α ε₀ ε a).1
  have hE0 : reactionFieldEnergy μ₀ (onsagerReactionCoeff μ₀ ε₀ ε a) =
      -(1 / 2) * onsagerFactor ε₀ ε a * μ₀ ^ 2 := by
    rw [onsagerReactionCoeff_eq_factor_mul]
    unfold reactionFieldEnergy
    ring
  have hfμ : 0 < onsagerFactor ε₀ ε a * μ₀ ^ 2 := mul_pos hf hμ2
  -- `x ≤ x / d` for `x > 0` and `0 < d ≤ 1`.
  have hdiv : onsagerFactor ε₀ ε a * μ₀ ^ 2 ≤
      onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α) := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hfμ.le hfα]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]
    nlinarith [mul_nonneg (abs_nonneg μ₀) hfα]
  · rw [hE, hE0]
    have h1 : -(1 / 2) * onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α) =
        -(1 / 2) * (onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α)) := by
      ring
    rw [h1]
    linarith
  · rw [hE]
    have h1 : -(1 / 2) * onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α) =
        -(1 / 2) * (onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α)) := by
      ring
    rw [h1]
    have : 0 < onsagerFactor ε₀ ε a * μ₀ ^ 2 / (1 - onsagerFactor ε₀ ε a * α) :=
      div_pos hfμ hd
    linarith

end Coelestis.Intermolecular
