import Coelestis.Bonding.QTAIM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for CB-10 · Zero flux and populations on the unit box

The constant positive density 2 on the unit cube satisfies the box theorem hypotheses.
Its population gives a known-answer integration check.
-/

open MeasureTheory

namespace Coelestis.Bonding.Test

private theorem unitBox_le : (0 : Fin 3 → ℝ) ≤ 1 := fun _ => zero_le_one

/-- The box has nonzero volume, and the constant positive density satisfies its flux
and smoothness hypotheses. -/
example : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
    densityLaplacian (fun _ => 2) x) = 0 := by
  apply integral_densityLaplacian_eq_zero_of_box_zeroFlux _ _ _ unitBox_le contDiff_const
  simp [densityGradient]

/-- The linear density given by the first coordinate has unit derivative in that direction. -/
example (x : Fin 3 → ℝ) : densityGradient (fun y => y 0) x 0 = 1 := by
  let coordinate : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ coordinate x (Pi.single 0 1) = 1
  rw [coordinate.fderiv]
  simp [coordinate]

/-- A density of 2 integrated over a volume of 1 gives population 2. -/
example : (∫ _x in Set.Icc (0 : Fin 3 → ℝ) 1, (2 : ℝ)) = 2 := by
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi_toReal unitBox_le]
  simp

/-! ### A non-constant density

`ρ(x) = cos(π x₀)` on the unit cube has gradient `(−π sin(π x₀), 0, 0)`, which vanishes on all six
faces but not inside, and Laplacian `−π² cos(π x₀) ≢ 0`. -/

private noncomputable def cosDensity (x : Fin 3 → ℝ) : ℝ := Real.cos (Real.pi * x 0)

private lemma cosDensity_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt cosDensity (-Real.sin (Real.pi * x 0) •
      (Real.pi • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_smul
    Real.pi).cos

private lemma cosDensity_gradient (x : Fin 3 → ℝ) (i : Fin 3) :
    densityGradient cosDensity x i =
      -Real.sin (Real.pi * x 0) * (Real.pi * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0) := by
  simp [densityGradient, (cosDensity_hasFDerivAt x).fderiv]

private lemma contDiff_cosDensity : ContDiff ℝ 2 cosDensity :=
  Real.contDiff_cos.comp (contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff)

/-- All hypotheses of the box theorem hold for the non-constant density `cos(π x₀)`: the normal
gradient vanishes on every face of the unit cube. -/
example : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, densityLaplacian cosDensity x) = 0 := by
  apply integral_densityLaplacian_eq_zero_of_box_zeroFlux _ _ _ unitBox_le contDiff_cosDensity
  intro i y _
  rw [cosDensity_gradient, cosDensity_gradient]
  fin_cases i <;> simp

/-- The zero-flux hypothesis is not trivially satisfied: inside the cube the gradient is non-zero,
e.g. `∂₀ρ = −π` at the centre. -/
example : densityGradient cosDensity (fun _ => 1 / 2) 0 = -Real.pi := by
  rw [cosDensity_gradient]
  have hhalf : Real.pi * 2⁻¹ = Real.pi / 2 := by ring
  simp [hhalf]

/-- `sum_basin_populations` for the two half-boxes `x₀ ≤ 1/2` and `x₀ > 1/2` of the unit cube with
the density `cos(π x₀)`. -/
example :
    (∑ i : Fin 2, ∫ x in (![Set.Icc (0 : Fin 3 → ℝ) 1 ∩ {x | x 0 ≤ 1 / 2},
        Set.Icc (0 : Fin 3 → ℝ) 1 ∩ {x | 1 / 2 < x 0}] i), cosDensity x) =
      ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, cosDensity x := by
  apply sum_basin_populations
  · intro i
    fin_cases i
    · exact measurableSet_Icc.inter (measurableSet_le (measurable_pi_apply 0) measurable_const)
    · exact measurableSet_Icc.inter (measurableSet_lt measurable_const (measurable_pi_apply 0))
  · intro i j hij
    apply Disjoint.aedisjoint
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun x hx hx' =>
        (not_le.mpr (show (1 : ℝ) / 2 < x 0 from hx'.2)) (show x 0 ≤ 1 / 2 from hx.2)
    · exact Set.disjoint_left.2 fun x hx hx' =>
        (not_le.mpr (show (1 : ℝ) / 2 < x 0 from hx.2)) (show x 0 ≤ 1 / 2 from hx'.2)
    · exact absurd rfl hij
  · have hU : (⋃ i, (![Set.Icc (0 : Fin 3 → ℝ) 1 ∩ {x | x 0 ≤ 1 / 2},
        Set.Icc (0 : Fin 3 → ℝ) 1 ∩ {x | 1 / 2 < x 0}] i)) = Set.Icc (0 : Fin 3 → ℝ) 1 := by
      ext x
      rcases le_or_gt (x 0) 2⁻¹ with h | h
      · simp [Fin.exists_fin_two, h]
      · simp [Fin.exists_fin_two, h, not_le.mpr h]
    rw [hU]
    all_goals first | exact Filter.Eventually.of_forall fun _ => rfl | rfl
  · exact (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0))).integrableOn_Icc

end Coelestis.Bonding.Test
