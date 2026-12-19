import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# Gell–Mann–Low endpoint limit (QF-137, supplement to QF-31)

At unit coupling, write the incoming switched state as its scalar reference overlap
times the normalized state. Use units with ħ = 1. Given the exact endpoint switching
identity (Molinari, arXiv:math-ph/0612030, Eq. 13, incoming sign), the product rule and
reference projection give an eigenvector in the limit if the normalized state
converges and its coupling derivative multiplied by the switching rate vanishes.

This is the endpoint implication for bounded complex Hamiltonians, including
finite-dimensional ones. Construction of the propagator, the endpoint switching
identity from Schrödinger evolution, control of the scaled derivative from physical
assumptions, and identification of the limiting eigenvalue as the ground energy
remain outside this result.
-/

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A normalized incoming endpoint is an eigenvector in the adiabatic limit, under
the exact unnormalized switching identity and decay of the scaled shape derivative.
Here `overlap ε g • normalized ε g` is the incoming state, `reference` is its overlap
functional, and `freeEnergy` is the initial eigenvalue. -/
theorem gellMannLow_endpoint_eigenvector
    (H : E →L[ℂ] E) (reference : E →L[ℂ] ℂ) (freeEnergy : ℂ)
    (overlap : ℝ → ℝ → ℂ) (normalized : ℝ → ℝ → E)
    (overlapDeriv : ℝ → ℂ) (shapeDeriv : ℝ → E)
    (rawDeriv : ℝ → E) (limitState : E)
    (hEndpoint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      overlap ε 1 ≠ 0 ∧ reference (normalized ε 1) = 1 ∧
      HasDerivAt (overlap ε) (overlapDeriv ε) 1 ∧
      HasDerivAt (normalized ε) (shapeDeriv ε) 1 ∧
      HasDerivAt (fun g => overlap ε g • normalized ε g) (rawDeriv ε) 1 ∧
      (Complex.I * (ε : ℂ)) • rawDeriv ε =
        H (overlap ε 1 • normalized ε 1) - freeEnergy • (overlap ε 1 • normalized ε 1))
    (hLimit : Tendsto (fun ε => normalized ε 1) (𝓝[>] (0 : ℝ)) (𝓝 limitState))
    (hShape : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) • shapeDeriv ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    reference limitState = 1 ∧ limitState ≠ 0 ∧
      H limitState = reference (H limitState) • limitState := by
  let correction (ε : ℝ) : E := (Complex.I * (ε : ℂ)) • shapeDeriv ε
  have hRef : reference limitState = 1 := by
    apply tendsto_nhds_unique
      (reference.continuous.continuousAt.tendsto.comp hLimit)
    apply tendsto_const_nhds.congr'
    exact hEndpoint.mono fun _ h => h.2.1.symm
  have hNonzero : limitState ≠ 0 := by
    intro hZero
    simp [hZero] at hRef
  have hResidual : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      H (normalized ε 1) - reference (H (normalized ε 1)) • normalized ε 1 =
        correction ε - reference (correction ε) • normalized ε 1 := by
    filter_upwards [hEndpoint] with ε ⟨hOverlap, hUnit, hOverlapD, hShapeD, hRawD, hSwitch⟩
    let a := overlap ε 1
    let v := normalized ε 1
    let c := Complex.I * (ε : ℂ)
    have hDerivative : rawDeriv ε = a • shapeDeriv ε + overlapDeriv ε • v :=
      hRawD.unique (hOverlapD.smul hShapeD)
    have hEquation : H v = correction ε + (freeEnergy + c * overlapDeriv ε / a) • v := by
      apply smul_right_injective E hOverlap
      change a • H v = a • (c • shapeDeriv ε + (freeEnergy + c * overlapDeriv ε / a) • v)
      change c • rawDeriv ε = H (a • v) - freeEnergy • (a • v) at hSwitch
      rw [hDerivative, map_smul] at hSwitch
      have hSum := (eq_sub_iff_add_eq.mp hSwitch).symm
      rw [hSum]
      match_scalars <;> field_simp [show a ≠ 0 from hOverlap]
      ring
    have hEnergy : reference (H v) = reference (correction ε) +
        (freeEnergy + c * overlapDeriv ε / a) := by
      rw [hEquation, map_add, map_smul, map_smul, show reference v = 1 from hUnit]
      simp [smul_eq_mul]
    change H v - reference (H v) • v = correction ε - reference (correction ε) • v
    rw [hEnergy, hEquation]
    module
  have hHLimit := H.continuous.continuousAt.tendsto.comp hLimit
  have hReferenceLimit := reference.continuous.continuousAt.tendsto.comp hHLimit
  have hCorrection : Tendsto correction (𝓝[>] (0 : ℝ)) (𝓝 0) := hShape
  have hCorrectionRef : Tendsto (fun ε => reference (correction ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using reference.continuous.continuousAt.tendsto.comp hCorrection
  have hZeroLimit := hCorrection.sub (hCorrectionRef.smul hLimit)
  have hEigen := tendsto_nhds_unique (hHLimit.sub (hReferenceLimit.smul hLimit))
    (hZeroLimit.congr' (hResidual.mono fun _ h => h.symm))
  exact ⟨hRef, hNonzero, sub_eq_zero.mp (by simpa using hEigen)⟩

end Coelestis.QuantumFieldTheory
