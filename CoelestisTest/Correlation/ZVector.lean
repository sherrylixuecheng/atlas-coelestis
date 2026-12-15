import Coelestis.Correlation.ZVector

/-!
# Tests for CR-15 · Z-vector first derivatives

Take two external parameters and one internal parameter. The residual equation is
`x₀ - x₁ + t₀ = 0`, and the energy is `3 x₁ + 2 t₀`, with a nonzero internal energy
derivative. The solution branch is `t₀ = x₁ - x₀`. Both external derivative components
therefore contain a nonzero response correction, giving gradient `(-2, 5)`.
-/

namespace Coelestis.Correlation.Test

open ContinuousLinearMap Filter
open scoped Topology

noncomputable section

private def external₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private def external₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1

private def energyExternal : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (3 : ℝ) • external₁

private def energyInternal : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.proj 0

private def residualExternal : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ => external₀ - external₁

private def residualInternal : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearEquiv.refl ℝ _

private def energy := energyExternal.coprod energyInternal
private def residual := residualExternal.coprod (residualInternal : (Fin 1 → ℝ) →L[ℝ] _)
private def branch := -residualExternal

example : energyInternal (fun _ => 1) = 2 := by
  simp [energyInternal]

example : zVector residualInternal energyInternal (fun _ => 3) = -6 := by
  norm_num [zVector, residualInternal, energyInternal]

example :
    HasFDerivAt (fun y => energy (y, branch y))
      ((-2 : ℝ) • external₀ + (5 : ℝ) • external₁)
      (0 : Fin 2 → ℝ) := by
  have hConstraint : ∀ᶠ y in 𝓝 (0 : Fin 2 → ℝ), residual (y, branch y) = 0 :=
    Filter.Eventually.of_forall fun y => by simp [residual, branch, residualInternal]
  have hDerivative := zVector_energy_hasFDerivAt (x := (0 : Fin 2 → ℝ)) (t := 0)
    energy.hasFDerivAt residual.hasFDerivAt
    (show branch 0 = 0 from map_zero branch) branch.differentiableAt hConstraint
  convert hDerivative using 1
  ext dx
  simp [zVector, residualInternal, residualExternal, energyInternal, energyExternal]
  ring

end

end Coelestis.Correlation.Test
