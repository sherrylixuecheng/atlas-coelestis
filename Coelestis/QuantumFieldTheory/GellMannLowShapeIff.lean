import Coelestis.QuantumFieldTheory.GellMannLowEndpoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# QF-92, QF-146 · The shape condition is equivalent to the eigenvector conclusion

Setting: that of `gellMannLow_endpoint_eigenvector`, with the unit normalization of the incoming
state holding near coupling one and not only at one.

* `gellMannLow_shape_iff_eigenvector`: once the normalized state converges, decay of the scaled
  shape derivative holds if and only if the limit is an eigenvector. So the hypothesis cannot be
  weakened within this argument, and it is not implied by convergence.
* `gellMannLow_witness_not_eigenvector`: the limiting vector of the explicit three-level model in
  the catalogue notes is not an eigenvector. That the adiabatic limit of that model is
      this vector is
  proved on paper only and is not part of this file.

Proof idea: the exact residual identity expresses `H n - ⟨Φ₀, H n⟩ n` as the scaled shape
derivative, because the reference functional kills a derivative at constant normalization.

Catalogue ids QF-92, QF-146. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- **QF-92 · The shape condition is necessary and sufficient.** -/
theorem gellMannLow_shape_iff_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E →L[ℂ] E) (reference : E →L[ℂ] ℂ) (freeEnergy : ℂ)
    (overlap : ℝ → ℝ → ℂ) (normalized : ℝ → ℝ → E)
    (overlapDeriv : ℝ → ℂ) (shapeDeriv rawDeriv : ℝ → E) (limitState : E)
    (hEndpoint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      overlap ε 1 ≠ 0 ∧ (∀ᶠ g in 𝓝 (1 : ℝ), reference (normalized ε g) = 1) ∧
      HasDerivAt (overlap ε) (overlapDeriv ε) 1 ∧
      HasDerivAt (normalized ε) (shapeDeriv ε) 1 ∧
      HasDerivAt (fun g => overlap ε g • normalized ε g) (rawDeriv ε) 1 ∧
      (Complex.I * (ε : ℂ)) • rawDeriv ε =
        H (overlap ε 1 • normalized ε 1) - freeEnergy • (overlap ε 1 • normalized ε 1))
    (hLimit : Tendsto (fun ε => normalized ε 1) (𝓝[>] (0 : ℝ)) (𝓝 limitState)) :
    Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) • shapeDeriv ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
      H limitState = reference (H limitState) • limitState := by
  have hResidual : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      H (normalized ε 1) - reference (H (normalized ε 1)) • normalized ε 1 =
        (Complex.I * (ε : ℂ)) • shapeDeriv ε := by
    filter_upwards [hEndpoint] with ε ⟨hOverlap, hUnit, hOverlapD, hShapeD, hRawD, hSwitch⟩
    have hUnitOne : reference (normalized ε 1) = 1 := hUnit.self_of_nhds
    have hRefShape : reference (shapeDeriv ε) = 0 := by
      have h : HasDerivAt (fun g => reference (normalized ε g)) (reference (shapeDeriv ε)) 1 :=
        (reference.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 1 hShapeD
      have hOne : HasDerivAt (fun _ : ℝ => (1 : ℂ)) (reference (shapeDeriv ε)) 1 :=
        h.congr_of_eventuallyEq (hUnit.mono fun _ hg => hg.symm)
      exact hOne.unique (hasDerivAt_const (1 : ℝ) (1 : ℂ))
    set a := overlap ε 1 with ha
    set v := normalized ε 1 with hv
    set c := Complex.I * (ε : ℂ) with hc
    have hDerivative : rawDeriv ε = a • shapeDeriv ε + overlapDeriv ε • v :=
      hRawD.unique (hOverlapD.smul hShapeD)
    have hEquation : H v = c • shapeDeriv ε + (freeEnergy + c * overlapDeriv ε / a) • v := by
      apply smul_right_injective E hOverlap
      change a • H v = a • (c • shapeDeriv ε + (freeEnergy + c * overlapDeriv ε / a) • v)
      rw [hDerivative, map_smul] at hSwitch
      have hSum := (eq_sub_iff_add_eq.mp hSwitch).symm
      rw [hSum]
      match_scalars <;> field_simp [show a ≠ 0 from hOverlap]
      ring
    have hEnergy : reference (H v) = freeEnergy + c * overlapDeriv ε / a := by
      rw [hEquation, map_add, map_smul, map_smul, hUnitOne, hRefShape]
      simp
    rw [hEnergy, hEquation]
    module
  have hHLimit : Tendsto (fun ε => H (normalized ε 1)) (𝓝[>] (0 : ℝ)) (𝓝 (H limitState)) :=
    (H.continuous.tendsto limitState).comp hLimit
  have hRefLimit : Tendsto (fun ε => reference (H (normalized ε 1))) (𝓝[>] (0 : ℝ))
      (𝓝 (reference (H limitState))) :=
    (reference.continuous.tendsto (H limitState)).comp hHLimit
  have hResidualLimit := (hHLimit.sub (hRefLimit.smul hLimit)).congr' hResidual
  constructor
  · intro hShape
    exact sub_eq_zero.1 (tendsto_nhds_unique hResidualLimit hShape)
  · intro hEigen
    rwa [sub_eq_zero.2 hEigen] at hResidualLimit

/-- **QF-146 · The limiting vector of the three-level model is not an eigenvector.** With
`a = log (3/2) - 1`, the vector `(1, √3/2, -1/2)` satisfies no eigenvalue equation for the
Hamiltonian
with first diagonal entry `a` and lower block `[[0, √3], [√3, 2]]`. -/
theorem gellMannLow_witness_not_eigenvector :
    ¬ ∃ E : ℝ,
      (Real.log (3 / 2) - 1) * 1 = E * 1 ∧
      √3 * (-1 / 2) = E * (√3 / 2) ∧
      √3 * (√3 / 2) + 2 * (-1 / 2) = E * (-1 / 2) := by
  rintro ⟨E, hFirst, hSecond, -⟩
  have hRoot : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hE : E = -1 := by
    have h : √3 * (E + 1) = 0 := by linear_combination (-2) * hSecond
    linarith [(mul_eq_zero.1 h).resolve_left hRoot.ne']
  have hLog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  linarith

end Coelestis.QuantumFieldTheory
