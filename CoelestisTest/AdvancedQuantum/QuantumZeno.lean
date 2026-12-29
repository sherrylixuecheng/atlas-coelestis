import Coelestis.AdvancedQuantum.QuantumZeno
import Hilbert6.Spectral.Unbounded.Eigenvector

/-!
# Tests for QA-14 · Quantum Zeno effect

1. **The hypotheses can hold together**: the qubit Hamiltonian `H = σₓ` is Hermitian and
   `ψ = |0⟩` is a unit vector.
2. **Known answers**: for `H = σₓ`, `ψ = |0⟩` the projector is `diag(1, 0)`, the mean energy is
   `0` and the energy variance is `1`; with no time elapsed the survival amplitude is `1`; with no
   measurement (`N = 0`) the survival probability is `1`.
3. **The theorems applied**: Rabi oscillation out of `|0⟩` is frozen by frequent measurement,
   `p_N(t) → 1`, and the short-time bound reads `1 − s² ≤ |⟨0, e^{−isσₓ} 0⟩|²` (whose exact value
   is `cos² s`).
-/

open Matrix Filter Topology

namespace Coelestis.AdvancedQuantum.Test

/-- Pauli `σₓ`. -/
private def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The state `|0⟩`. -/
private def ket0 : Fin 2 → ℂ := ![1, 0]

private theorem sigmaX_isHermitian : sigmaX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX]

private theorem ket0_unit : star ket0 ⬝ᵥ ket0 = 1 := by
  simp [ket0, dotProduct, Fin.sum_univ_two]

/-- Test 1: the hypotheses hold together. -/
example : sigmaX.IsHermitian ∧ star ket0 ⬝ᵥ ket0 = 1 := ⟨sigmaX_isHermitian, ket0_unit⟩

/-- Test 2: the projector onto `|0⟩` is `diag(1, 0)`. -/
example : projector ket0 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projector, ket0, vecMulVec]

/-- Test 2: `⟨0|σₓ|0⟩ = 0`. -/
private theorem energyMean_sigmaX : energyMean sigmaX ket0 = 0 := by
  simp [energyMean, sigmaX, ket0, dotProduct, mulVec, Fin.sum_univ_two]

/-- Test 2: `(Δσₓ)² = 1` in `|0⟩`. -/
private theorem energyVariance_sigmaX : energyVariance sigmaX ket0 = 1 := by
  rw [energyVariance, energyMean_sigmaX]
  simp [sigmaX, ket0, dotProduct, mulVec, Fin.sum_univ_two]

/-- Test 2: no elapsed time, survival amplitude `1`. -/
example : survivalAmplitude sigmaX ket0 0 = 1 := by
  simp [survivalAmplitude, propagator, ket0, dotProduct, Fin.sum_univ_two]

/-- Test 2: with `N = 0` measurements the probability is `1`. -/
example (t : ℝ) : zenoSurvivalProbability sigmaX ket0 t 0 = 1 := by
  simp [zenoSurvivalProbability]

/-- Test 3: short-time bound for `σₓ`. -/
example (s : ℝ) : 1 - s ^ 2 ≤ Complex.normSq (survivalAmplitude sigmaX ket0 s) := by
  simpa [energyVariance_sigmaX] using
    one_sub_energyVariance_mul_sq_le sigmaX_isHermitian ket0_unit s

/-- Test 3: the Zeno limit for the Rabi-oscillating qubit. -/
example (t : ℝ) :
    Tendsto (fun N : ℕ => zenoSurvivalProbability sigmaX ket0 t N) atTop (𝓝 1) :=
  tendsto_zenoSurvivalProbability sigmaX_isHermitian ket0_unit t


-- ==== appended: R-QA14-NE34 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### Unbounded section: witness and known answers

On `H = ℂ` take the self-adjoint operator `A = 1` with domain `⊤` and the unit vector `ψ = 1`.
1. **The hypotheses hold together**: `IsSelfAdjoint A`, `ψ ∈ D(A)`, `‖ψ‖ = 1`.
2. **Known answers**: mean energy `1`, variance `0`, `Pψ = ψ`, amplitude `1` at `s = 0`,
   probability `1` with `N = 0` measurements.
3. **The theorems applied**: with zero variance the short-time bound forces survival probability
   `≥ 1` at every time (an eigenvector does not decay), and the Zeno limit holds.
-/

section Unbounded

open scoped InnerProductSpace

/-- The identity operator on `ℂ` as a self-adjoint `LinearPMap` with domain `⊤`. -/
private noncomputable def idOp : ℂ →ₗ.[ℂ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

private theorem idOp_isSelfAdjoint : IsSelfAdjoint idOp := by
  rw [LinearPMap.isSelfAdjoint_def]
  change (((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤).adjoint = _
  rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense (1 : ℂ →L[ℂ] ℂ)
    (by simp [dense_univ])]
  rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  rfl

/-- The unit vector `1 ∈ D(A)`. -/
private def one : idOp.domain := ⟨1, Submodule.mem_top⟩

private theorem one_unit : ‖((one : idOp.domain) : ℂ)‖ = 1 := by
  simp [one]

/-- Test 1: the hypotheses hold together. -/
example : IsSelfAdjoint idOp ∧ ‖((one : idOp.domain) : ℂ)‖ = 1 :=
  ⟨idOp_isSelfAdjoint, one_unit⟩

/-- Test 2: mean energy `⟨1, A 1⟩ = 1`. -/
private theorem unboundedEnergyMean_one : unboundedEnergyMean idOp one = 1 := by
  simp [unboundedEnergyMean, idOp, one]

/-- Test 2: variance `‖A 1‖² − 1² = 0`. -/
private theorem unboundedEnergyVariance_one : unboundedEnergyVariance idOp one = 0 := by
  rw [unboundedEnergyVariance, unboundedEnergyMean_one]
  simp [idOp, one]

/-- Test 2: the projector fixes `ψ`. -/
example : unboundedProjector (1 : ℂ) 1 = 1 := by
  simp [unboundedProjector]

/-- Test 2: no elapsed time, survival amplitude `1`. -/
example : unboundedSurvivalAmplitude idOp_isSelfAdjoint (1 : ℂ) 0 = 1 := by
  rw [unboundedSurvivalAmplitude, unboundedPropagator, neg_zero,
    (Hilbert6.Spectral.Stone.isOneParameterUnitaryGroup_expUnitary idOp_isSelfAdjoint).map_zero]
  simp

/-- Test 2: with `N = 0` measurements the probability is `1`. -/
example (t : ℝ) : unboundedZenoSurvivalProbability idOp_isSelfAdjoint (1 : ℂ) t 0 = 1 := by
  simp [unboundedZenoSurvivalProbability]

/-- Test 3: zero variance, so the survival probability stays `≥ 1` at every time. -/
example (s : ℝ) :
    1 ≤ Complex.normSq (unboundedSurvivalAmplitude idOp_isSelfAdjoint (1 : ℂ) s) := by
  have h := one_sub_unboundedEnergyVariance_mul_sq_le idOp_isSelfAdjoint one one_unit s
  rw [unboundedEnergyVariance_one, zero_mul, sub_zero] at h
  exact h

/-- Test 3: the Zeno limit for the witness. -/
example (t : ℝ) :
    Tendsto (fun N : ℕ => unboundedZenoSurvivalProbability idOp_isSelfAdjoint (1 : ℂ) t N)
      atTop (𝓝 1) :=
  tendsto_unboundedZenoSurvivalProbability idOp_isSelfAdjoint one one_unit t

end Unbounded

/-! ### Projection section: witness and known answers

`H = ℂ`, `A = 1`, `P = 1`, `ψ = 1`.
1. **The hypotheses hold together**: `ψ = 1` is an eigenvector of `A` with eigenvalue `1`, so its
   spectral measure sits at `{1}` and `E_A(|λ| ≥ Λ) = 0` for `Λ > 1`; the decay hypothesis holds.
2. **Known answer**: with `N = 0` measurements the survival probability is `‖ψ‖² = 1`.
3. **The theorem applied**: the Zeno limit `‖(P e^{−iAt/N} P)^N ψ‖² → 1`.
-/

section ZenoSubspace

open MeasureTheory

private theorem idOp_one_eigen :
    idOp ⟨(1 : ℂ), Submodule.mem_top⟩ = (((1 : ℝ) : ℂ)) • (1 : ℂ) := by
  simp [idOp]

/-- Test 1: `E_A(|λ| ≥ Λ) = 0` for `Λ > 1`. -/
private theorem spectralMeasure_tail_eq_zero {Λ : ℝ} (hΛ : 1 < Λ) :
    Hilbert6.Spectral.Unbounded.spectralMeasure idOp_isSelfAdjoint {x : ℝ | Λ ≤ |x|} = 0 := by
  set E := Hilbert6.Spectral.Unbounded.spectralMeasure idOp_isSelfAdjoint
  have h1 : E {(1 : ℝ)} (1 : ℂ) = 1 :=
    Hilbert6.Spectral.Unbounded.spectralMeasure_singleton_apply_of_eigenvector idOp_isSelfAdjoint
      Submodule.mem_top idOp_one_eigen
  have hone := (Hilbert6.Spectral.Unbounded.projectionValuedMeasure_apply_of_assoc_eq_zero E
    (1 : ℂ) (measurableSet_singleton (1 : ℝ))).1
  rw [h1, norm_one, one_pow, ENNReal.ofReal_one] at hone
  have huniv := E.assoc_apply (1 : ℂ) MeasurableSet.univ
  rw [Hilbert6.Spectral.ProjectionValuedMeasure.apply_univ] at huniv
  have huniv' : E.assoc (1 : ℂ) Set.univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), huniv]
    simp
  have hnull : E.assoc (1 : ℂ) {(1 : ℝ)}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), huniv', hone, tsub_self]
  have hS : MeasurableSet {x : ℝ | Λ ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hsub : {x : ℝ | Λ ≤ |x|} ⊆ {(1 : ℝ)}ᶜ := by
    intro x hx hx1
    rw [Set.mem_singleton_iff] at hx1
    subst hx1
    have : Λ ≤ |(1 : ℝ)| := hx
    rw [abs_one] at this
    linarith
  have hzero := ((Hilbert6.Spectral.Unbounded.projectionValuedMeasure_apply_of_assoc_eq_zero E
    (1 : ℂ) hS).2 (measure_mono_null hsub hnull)).1
  exact ContinuousLinearMap.ext_ring (by rw [hzero]; rfl)

/-- Test 1: the spectral decay hypothesis for `P = 1`. -/
private theorem decay_one : Tendsto (fun Λ : ℝ => Λ * ‖(1 : ℂ →L[ℂ] ℂ) *
    Hilbert6.Spectral.Unbounded.spectralMeasure idOp_isSelfAdjoint {x : ℝ | Λ ≤ |x|} *
      (1 : ℂ →L[ℂ] ℂ)‖) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Λ hΛ
  rw [spectralMeasure_tail_eq_zero hΛ]
  simp

/-- Test 2: with `N = 0` measurements the survival probability is `‖ψ‖² = 1`. -/
example (t : ℝ) :
    zenoSubspaceSurvivalProbability idOp_isSelfAdjoint (1 : ℂ →L[ℂ] ℂ) 1 t 0 = 1 := by
  simp [zenoSubspaceSurvivalProbability]

/-- Test 3: the Zeno limit in `ran P`. -/
example (t : ℝ) :
    Tendsto (fun N : ℕ => zenoSubspaceSurvivalProbability idOp_isSelfAdjoint
      (1 : ℂ →L[ℂ] ℂ) 1 t N) atTop (𝓝 (‖(1 : ℂ)‖ ^ 2)) :=
  tendsto_zenoSubspaceSurvivalProbability idOp_isSelfAdjoint (IsStarProjection.one _) decay_one rfl t

end ZenoSubspace

end Coelestis.AdvancedQuantum.Test
