import Coelestis.Bonding.MaximumHardness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Fin.VecNotation

/-! CB-11 · Non-vacuity and known answers for the fixed-chemical-potential model. -/

namespace Coelestis.Bonding

open scoped BigOperators

set_option autoImplicit false

private abbrev CellDensity := Fin 2 → ℝ

private def cellChemicalPotential (ρ : CellDensity) : ℝ := ρ 0

private def cellEnergy (ρ : CellDensity) : ℝ := -(ρ 0 - 2)^2 + (ρ 1 - 1)^2

private noncomputable def cellUniversalEnergy (ρ : CellDensity) : ℝ :=
  cellChemicalPotential ρ * (∑ i, ρ i) + cellEnergy ρ

private noncomputable abbrev cellGrandPotential (v : CellDensity) : CellDensity → ℝ :=
  maximumHardnessGrandPotential cellUniversalEnergy cellChemicalPotential v

private theorem cellGrandPotential_eq (v ρ : CellDensity) :
    cellGrandPotential v ρ = cellEnergy ρ + v 0 * ρ 0 + v 1 * ρ 1 := by
  simp only [cellGrandPotential, maximumHardnessGrandPotential, cellUniversalEnergy,
    Fin.sum_univ_two]
  ring

private theorem cellGrandPotential_zero : cellGrandPotential 0 = cellEnergy := by
  funext ρ
  simp [cellGrandPotential_eq]

private theorem cellDensity_ground (m : ℝ) :
    IsFixedChemicalPotentialGroundDensity Set.univ
      cellUniversalEnergy cellChemicalPotential 0 m ![m, 1] := by
  refine ⟨Set.mem_univ _, by simp [cellChemicalPotential], ?_⟩
  intro y _ hy
  change y 0 = m at hy
  change cellGrandPotential 0 ![m, 1] ≤ cellGrandPotential 0 y
  rw [cellGrandPotential_zero]
  have hSquare : -(m - 2)^2 ≤ -(m - 2)^2 + (y 1 - 1)^2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  simpa [cellEnergy, hy] using hSquare

private theorem cellTrial_representable :
    ∃ v, ‖v - 0‖ ≤ (2 : ℝ) ∧ IsFixedChemicalPotentialGroundDensity Set.univ
      cellUniversalEnergy cellChemicalPotential v 2 ![2, 2] := by
  refine ⟨![0, -2], ?_, Set.mem_univ _, by norm_num [cellChemicalPotential], ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)).2
    intro i
    fin_cases i <;> norm_num [Pi.sub_apply, Pi.zero_apply, Real.norm_eq_abs]
  · intro y _ hy
    change y 0 = 2 at hy
    change cellGrandPotential ![0, -2] ![2, 2] ≤ cellGrandPotential ![0, -2] y
    simp only [cellGrandPotential_eq, cellEnergy, hy, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hSquare : 0 ≤ (y 1 - 2)^2 := sq_nonneg _
    nlinarith

private theorem cellTrial_near : ‖(![2, 2] : CellDensity) - ![2, 1]‖ ≤ (1 : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  fin_cases i <;> norm_num [Pi.sub_apply, Real.norm_eq_abs]

private noncomputable abbrev cellX : CellDensity →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private noncomputable abbrev cellY : CellDensity →L[ℝ] ℝ := ContinuousLinearMap.proj 1

private noncomputable def cellGradient (ρ : CellDensity) : CellDensity →L[ℝ] ℝ :=
  (2 * (ρ 1 - 1)) • cellY - (2 * (ρ 0 - 2)) • cellX

private noncomputable def cellHessian : CellDensity →L[ℝ] CellDensity →L[ℝ] ℝ :=
  ((2 : ℝ) • cellY).smulRight cellY - ((2 : ℝ) • cellX).smulRight cellX

private theorem cellEnergy_hasFDerivAt (ρ : CellDensity) :
    HasFDerivAt cellEnergy (cellGradient ρ) ρ := by
  have hX := ((cellX.hasFDerivAt (x := ρ)).sub_const 2).pow 2
  have hY := ((cellY.hasFDerivAt (x := ρ)).sub_const 1).pow 2
  convert hY.sub hX using 1
  · funext z
    change -(z 0 - 2)^2 + (z 1 - 1)^2 = (z 1 - 1)^2 - (z 0 - 2)^2
    ring
  · apply ContinuousLinearMap.ext
    intro d
    simp [cellGradient, ContinuousLinearMap.proj_apply, two_nsmul, two_mul]

private theorem cellGradient_hasFDerivAt (ρ : CellDensity) :
    HasFDerivAt cellGradient cellHessian ρ := by
  have hX := (((cellX.hasFDerivAt (x := ρ)).sub_const 2).const_mul 2).smul_const cellX
  have hY := (((cellY.hasFDerivAt (x := ρ)).sub_const 1).const_mul 2).smul_const cellY
  exact hY.sub hX

private theorem cellEnergy_fderiv : fderiv ℝ cellEnergy = cellGradient := by
  funext ρ
  exact (cellEnergy_hasFDerivAt ρ).fderiv

private theorem cellTaylor_exact (ρ y : CellDensity) :
    grandPotentialTaylorIncrement (cellGrandPotential 0) ρ y =
      cellGrandPotential 0 y - cellGrandPotential 0 ρ := by
  rw [cellGrandPotential_zero, grandPotentialTaylorIncrement, cellEnergy_fderiv,
    (cellGradient_hasFDerivAt ρ).fderiv]
  simp only [cellEnergy, cellGradient, cellHessian, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
  ring

/-- The nearby trial is representable, so the exact variational comparison applies. -/
example :
    exactNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 2] ≤
      exactNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 1] :=
  exactNegativeSoftness_max one_pos (cellDensity_ground 2) cellTrial_near cellTrial_representable

/-- The strict comparison has exact negative softness −4 at the trial and −2 at the target. -/
example :
    exactNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 2] = -4 ∧
    exactNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 1] = -2 ∧
    exactNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 2] <
      exactNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 1] := by
  norm_num [exactNegativeSoftness, cellGrandPotential_zero, cellEnergy]

/-- The endpoint ground densities and exact Taylor increments exercise the quadratic bound. -/
example :
    quadraticNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 2] ≤
      quadraticNegativeSoftness (cellGrandPotential 0) ![3, 1] ![1, 1] 1 ![2, 1] := by
  have hPlus : IsFixedChemicalPotentialGroundDensity Set.univ
      cellUniversalEnergy cellChemicalPotential 0 (2 + 1) ![3, 1] := by
    norm_num
    exact cellDensity_ground 3
  have hMinus : IsFixedChemicalPotentialGroundDensity Set.univ
      cellUniversalEnergy cellChemicalPotential 0 (2 - 1) ![1, 1] := by
    norm_num
    exact cellDensity_ground 1
  have hBound := quadraticNegativeSoftness_le (ε := 0)
    one_pos (cellDensity_ground 2) hPlus hMinus cellTrial_near cellTrial_representable (by
      dsimp only
      intro ρ _
      change DifferentiableAt ℝ (cellGrandPotential 0) ρ ∧
        DifferentiableAt ℝ (fderiv ℝ (cellGrandPotential 0)) ρ ∧ _
      refine ⟨?_, ?_, ?_⟩
      · rw [cellGrandPotential_zero]
        exact (cellEnergy_hasFDerivAt ρ).differentiableAt
      · rw [cellGrandPotential_zero, cellEnergy_fderiv]
        exact (cellGradient_hasFDerivAt ρ).differentiableAt
      · intro y _ _
        change |cellGrandPotential 0 y - cellGrandPotential 0 ρ -
          grandPotentialTaylorIncrement (cellGrandPotential 0) ρ y| ≤ 0
        rw [cellTaylor_exact, sub_self, abs_zero])
  simpa using hBound

end Coelestis.Bonding
