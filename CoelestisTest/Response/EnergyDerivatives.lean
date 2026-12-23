import Coelestis.Response.EnergyDerivatives

/-!
# Tests for RS-04 · Properties as energy derivatives

Two-level model from RS-02: energies `0` and `Δ > 0`, one field direction, transition
dipole `⟨0|μ|1⟩ = m` and no permanent dipole, so `H(F) = [[0, −F m], [−F m̄, Δ]]`.

0. **Definition check**: `fieldHamiltonian` is fqchem's `perturbedHamiltonian` at coupling `1`.
1. **The hypotheses can hold together** (non-vacuity): the RS-02 witnesses (`twoLevel_ground`,
   `twoLevel_hermitian`) satisfy every hypothesis of RS-04, and RS-04.3 then gives a definite
   derivative.
2. **Known answer for the exact energy**: `fieldGroundEnergy` is the closed-form lowest eigenvalue
   `E₀(F) = (Δ − √(Δ² + 4|m|²F²)) / 2`, with a zero-field check of the closed form.
3. **Known answer for the curvature**: the actual second derivative at zero field is
   `−2|m|²/Δ`.
4. **The RS-04 statements on the example**: the finite-field polarizability limit (RS-04.6)
   evaluates to `−2|m|²/Δ`, and `2|m|²/Δ` is the energy-derivative polarizability (RS-04.8).
-/

set_option autoImplicit false

namespace Coelestis.Response.Test

open Matrix Filter
open scoped Topology

/-- Definition check: `fieldHamiltonian` is fqchem's `perturbedHamiltonian` (QM-06) at coupling
`t = 1` with the dipole perturbation `V(F)`. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : ι → ℝ)
    (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) :
    fieldHamiltonian e μ F =
      FQChem.StatePrep.PerturbationTheory.perturbedHamiltonian e (dipoleCoupling μ F) 1 := by
  simp [fieldHamiltonian, FQChem.StatePrep.PerturbationTheory.perturbedHamiltonian]

/-- Test 1: all RS-04 hypotheses hold for the two-level system, and RS-04.3 gives the derivative
`F ↦ −⟨0|μ|0⟩ F = 0`. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    HasFDerivAt (fieldGroundEnergy (twoLevelEnergies Δ) (twoLevelDipole m))
      (-∑ a, permanentDipole (twoLevelDipole m) 0 a •
        (ContinuousLinearMap.proj a : (Fin 1 → ℝ) →L[ℝ] ℝ)) 0 :=
  hasFDerivAt_fieldGroundEnergy _ _ 0 (twoLevel_hermitian m) (twoLevel_ground hΔ)

/-- Test 2: the exact model energy vanishes at zero field. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    fieldGroundEnergy (twoLevelEnergies Δ) (twoLevelDipole m) (0 : Fin 1 → ℝ) = 0 := by
  rw [twoLevel_fieldGroundEnergy hΔ]
  simp [twoLevelE, Real.sqrt_sq hΔ.le]

/-- Test 3: the exact second derivative agrees with the elementary two-level coefficient. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    HasDerivAt (deriv (fun t => fieldGroundEnergy (twoLevelEnergies Δ) (twoLevelDipole m)
        (fun _ => t))) (-(2 * Complex.normSq m / Δ)) 0 := by
  simpa only [twoLevel_alpha] using twoLevel_second_derivative hΔ m

/-- Test 4a: RS-04.6 on the example (`F = G = 1`): the finite-field second difference
`[E₀(2h) − 2E₀(0) + E₀(−2h)] / (4h²)` tends to `−2|m|²/Δ`. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) :
    Tendsto (fun h : ℝ =>
        (twoLevelE Δ m (2 * h) - twoLevelE Δ m 0 - twoLevelE Δ m 0 + twoLevelE Δ m (-(2 * h))) /
          (4 * h ^ 2))
      (𝓝[≠] 0) (𝓝 (-(2 * Complex.normSq m / Δ))) := by
  have := tendsto_finiteField_polarizability (twoLevelEnergies Δ) (twoLevelDipole m) 0
    (twoLevel_hermitian m) (twoLevel_ground hΔ) (fun _ => 1) (fun _ => 1)
  simp only [twoLevel_fieldGroundEnergy hΔ] at this
  convert this using 2
  · simp
    ring_nf
  · simp [dotProduct, mulVec, twoLevel_alpha]

/-- Test 4b: `2|m|²/Δ` is the energy-derivative polarizability of the two-level system (RS-04.8),
and no other `1 × 1` matrix is. -/
example {Δ : ℝ} (hΔ : 0 < Δ) (m : ℂ) (α : Matrix (Fin 1) (Fin 1) ℝ) :
    IsFieldPolarizability (twoLevelEnergies Δ) (twoLevelDipole m) α ↔
      α = Matrix.of fun _ _ => 2 * Complex.normSq m / Δ := by
  rw [isFieldPolarizability_iff _ _ 0 (twoLevel_hermitian m) (twoLevel_ground hΔ)]
  constructor <;> rintro rfl <;> ext a b <;> simp [twoLevel_alpha]

/-- Test 5 (concrete known answer): `Δ = 4`, `m = 1`, `F = 3/2` gives
`E₀ = (4 − √(16 + 9)) / 2 = −1/2`. -/
example :
    fieldGroundEnergy (twoLevelEnergies 4) (twoLevelDipole 1) (fun _ => 3 / 2) = -1 / 2 := by
  rw [twoLevel_fieldGroundEnergy (by norm_num)]
  have h : √((4 : ℝ) ^ 2 + 4 * Complex.normSq 1 * (3 / 2) ^ 2) = 5 := by
    rw [Complex.normSq_one, show (4 : ℝ) ^ 2 + 4 * 1 * (3 / 2) ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [twoLevelE]
  rw [h]
  norm_num

/-- Test 6 (concrete curvature): `Δ = 2`, `m = 1` gives `E₀''(0) = −2·1/2 = −1`. -/
example :
    HasDerivAt (deriv (fun t => fieldGroundEnergy (twoLevelEnergies 2) (twoLevelDipole 1)
        (fun _ => t))) (-1) 0 := by
  have h := twoLevel_second_derivative (Δ := 2) (by norm_num) 1
  rw [twoLevel_alpha, Complex.normSq_one] at h
  convert h using 1
  norm_num

end Coelestis.Response.Test
