import Coelestis.Intermolecular.OnsagerPolarizableDipole

/-! Tests for IM-09.8–IM-09.13: Onsager reaction field of a polarizable dipole. -/

set_option autoImplicit false

open Real Coelestis.Intermolecular

/-- Known answer: at `ε = 1` (no dielectric) the reaction-field factor vanishes. -/
example (ε₀ a : ℝ) : onsagerFactor ε₀ 1 a = 0 := by
  simp [onsagerFactor]

/-- Known answer: with `fα = 1/2` the self-consistent dipole is twice the permanent one. -/
example (μ₀ α ε₀ ε a : ℝ) (h : onsagerFactor ε₀ ε a * α = 1 / 2) :
    μ₀ / (1 - onsagerFactor ε₀ ε a * α) = 2 * μ₀ := by
  rw [h]
  ring

/-- Non-vacuity: `ε₀ = 1`, `ε = 2`, `a = 1`, `α = 0`, `μ₀ = 1` satisfy every hypothesis of the
enhancement theorem (`fα = 0 < 1`). -/
example :
    |(1 : ℝ)| ≤ |1 / (1 - onsagerFactor 1 2 1 * 0)| ∧
    reactionFieldEnergy 1 (onsagerReactionCoeff (1 / (1 - onsagerFactor 1 2 1 * 0)) 1 2 1) ≤
      reactionFieldEnergy 1 (onsagerReactionCoeff 1 1 2 1) ∧
    reactionFieldEnergy 1 (onsagerReactionCoeff (1 / (1 - onsagerFactor 1 2 1 * 0)) 1 2 1) < 0 :=
  onsager_polarizable_enhancement 1 0 one_pos (by norm_num) one_pos le_rfl (by norm_num)
    one_ne_zero

/-- Non-vacuity with nonzero polarizability: `α = π`, so `fα = 1/10 < 1` for
`ε₀ = 1`, `ε = 2`, `a = 1` (`f = 2/(5 · 4π)`). -/
example : onsagerFactor 1 2 1 * π < 1 := by
  have hpi := pi_pos
  have h : onsagerFactor 1 2 1 * π = 1 / 10 := by
    unfold onsagerFactor
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  rw [h]
  norm_num

/-- The self-consistency equation has the stated solution for a concrete resonance-free case. -/
example (μ₀ : ℝ) :
    μ₀ / (1 - onsagerFactor 1 2 1 * π) =
      μ₀ + π * onsagerReactionCoeff (μ₀ / (1 - onsagerFactor 1 2 1 * π)) 1 2 1 := by
  have hpi := pi_pos
  have h : onsagerFactor 1 2 1 * π = 1 / 10 := by
    unfold onsagerFactor
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  exact ((onsager_polarizable_selfConsistent_iff μ₀ π _ 1 2 1 (by rw [h]; norm_num)).mpr
    rfl)

/-- Known answer for IM-09.13 with `fα = 1/10` (`ε₀ = 1`, `ε = 2`, `a = 1`, `α = π`) and `μ₀ = 9`:
`μ* = 10`, `R* = 10 f`, and both sides equal `−45 f`. -/
example :
    reactionFieldEnergy 9 (onsagerReactionCoeff (9 / (1 - onsagerFactor 1 2 1 * π)) 1 2 1) =
      -(1 / 2) * (9 / (1 - onsagerFactor 1 2 1 * π)) *
          onsagerReactionCoeff (9 / (1 - onsagerFactor 1 2 1 * π)) 1 2 1 +
        (1 / 2) * π * onsagerReactionCoeff (9 / (1 - onsagerFactor 1 2 1 * π)) 1 2 1 ^ 2 := by
  have hpi := pi_pos
  have h : onsagerFactor 1 2 1 * π = 1 / 10 := by
    unfold onsagerFactor
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  exact onsager_polarizable_energy_work_split 9 π 1 2 1 (by rw [h]; norm_num)

/-- Known answer: the split value is `−½ μ₀ R* = −45 f` at the point above. -/
example :
    reactionFieldEnergy 9 (onsagerReactionCoeff (9 / (1 - onsagerFactor 1 2 1 * π)) 1 2 1) =
      -45 * onsagerFactor 1 2 1 := by
  have hpi := pi_pos
  have h : onsagerFactor 1 2 1 * π = 1 / 10 := by
    unfold onsagerFactor
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  rw [onsagerReactionCoeff_eq_factor_mul, h]
  unfold reactionFieldEnergy
  ring
