import Coelestis.Electromagnetism.LorenzGaugeResidualAssembly

/-! # EL-07 · A nonconstant smooth homogeneous residual -/

set_option autoImplicit false

open Coelestis.Electromagnetism Electromagnetism ElectromagneticPotential Minkowski
  WaveEquation SpaceTime minkowskiMatrix
open scoped ContDiff

private noncomputable def timeResidual : smoothFields 1 ℝ :=
  ⟨fun x => x (Sum.inl 0), by
    change ContDiff ℝ ∞ (fun x : SpaceTime 1 => x (Sum.inl 0))
    exact (Lorentz.Vector.coordCLM (Sum.inl 0)).contDiff⟩

/-- The affine time coordinate is a homogeneous residual. Applied to the
zero potential it produces a nonzero time component in Lorenz gauge. -/
example :
    (∀ x : SpaceTime 1, ∑ μ, ∂_ μ (fun y =>
      gaugeTransform (timeResidual : SpaceTime 1 → ℝ) (0 : ElectromagneticPotential 1) y μ) x = 0) ∧
    gaugeTransform (timeResidual : SpaceTime 1 → ℝ) (0 : ElectromagneticPotential 1) 0
      (Sum.inl 0) = 1 := by
  have hWave : smoothWaveOperator timeResidual = 0 := by
    apply Subtype.ext
    change (smoothWaveOperator timeResidual : SpaceTime 1 → ℝ) = 0
    rw [smoothWaveOperator_coe]
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro μ _
    have hDeriv : ∂_ μ (timeResidual : SpaceTime 1 → ℝ) =
        fun _ => if μ = Sum.inl (0 : Fin 1) then 1 else 0 := by
      change ∂_ μ (fun x : SpaceTime 1 => x (Sum.inl 0)) = _
      rw [SpaceTime.deriv_coord]
      split_ifs <;> rfl
    rw [hDeriv, SpaceTime.deriv_const, Pi.zero_apply, mul_zero]
  let A : ElectromagneticPotential 1 := 0
  have hA : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ (fun _ : SpaceTime 1 => (0 : Lorentz.Vector 1))
    exact contDiff_const
  have hBase : ∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform
      ((0 : smoothFields 1 ℝ) : SpaceTime 1 → ℝ) A y μ) x = 0 := by
    intro x
    change ∑ μ, ∂_ μ (fun y => gaugeTransform (0 : SpaceTime 1 → ℝ) A y μ) x = 0
    rw [gaugeTransform_zero]
    simp [A, SpaceTime.deriv_const]
  refine ⟨?_, ?_⟩
  · have h := (lorenz_gauge_residual_iff_homogeneous A hA 0 timeResidual hBase).2 hWave
    simpa only [zero_add] using h
  · simp [gaugeTransform_apply, ofGradient_apply, timeResidual, SpaceTime.deriv_coord,
      minkowskiMatrix.inl_0_inl_0]
