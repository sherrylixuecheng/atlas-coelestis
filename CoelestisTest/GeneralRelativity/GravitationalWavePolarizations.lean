import Coelestis.GeneralRelativity.GravitationalWavePolarizations

/-!
# Tests for GR-08 · Linearized gravity: two transverse-traceless polarizations

1. **The hypotheses can hold together**: for `ω = 1 ≠ 0`, the plus and cross polarizations, and a
   gauge-shifted plus polarization that is neither transverse nor traceless, are symmetric
   amplitudes in harmonic gauge.
2. **Known answer**: `k_μ = (−2, 0, 0, 2)` for `ω = 2`; `k^μ k_μ = 0`; `η` squares to the identity;
   `h₊` and `h×` are traceless and transverse (`h_0ν = 0`).
3. **Known answer**: the gauge shift by `ξ = (1, 0, 0, 0)` at `ω = 1` has `δh_tt = −2`, `δh_tz = 1`.
4. **Known answer**: `h = diag(1, 0, 0, 0)` is not in harmonic gauge: `k^μ h̄_μ0 = ω / 2 ≠ 0`.
5. **Known answer** through the main theorem: the TT coefficients of `h₊ + 2 h×` are `(1, 2)`.
-/

namespace Coelestis.GeneralRelativity.Test

open Matrix Coelestis.GeneralRelativity

/-- Membership in harmonic gauge for `ω = 1`, checked entry by entry. -/
private theorem mem_one (h : Matrix (Fin 4) (Fin 4) ℝ) (hS : hᵀ = h)
    (hG : ∀ ν, (kUp 1 ᵥ* traceReverse h) ν = 0) : h ∈ harmonicGauge 1 :=
  ⟨hS, funext hG⟩

/-- Test 1: `h₊` is a harmonic-gauge amplitude for `ω = 1`. -/
private theorem hPlus_mem : hPlus ∈ harmonicGauge 1 := by
  refine mem_one _ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hPlus]
  · intro ν
    fin_cases ν <;> simp [vecMul, dotProduct, Fin.sum_univ_four, traceReverse, kUp, eta, trace,
      diagonal_mul, hPlus]

/-- Test 1: `h×` is a harmonic-gauge amplitude for `ω = 1`. -/
private theorem hCross_mem : hCross ∈ harmonicGauge 1 := by
  refine mem_one _ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hCross]
  · intro ν
    fin_cases ν <;> simp [vecMul, dotProduct, Fin.sum_univ_four, traceReverse, kUp, eta, trace,
      diagonal_mul, hCross]

private def shiftedPlusWitness : Matrix (Fin 4) (Fin 4) ℝ :=
  hPlus + gaugeShift 1 ![1, 2, 3, 4]

private theorem shiftedPlusWitness_entries :
    shiftedPlusWitness =
      !![-2, -2, -3, -3; -2, 1, 0, 2; -3, 0, -1, 3; -3, 2, 3, 8] := by
  have hk : kDown 1 = ![-1, 0, 0, 1] := by
    ext i; fin_cases i <;> simp [kDown, kUp, eta, mulVec_diagonal]
  simp only [shiftedPlusWitness, gaugeShift, LinearMap.coe_mk, AddHom.coe_mk, hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hPlus] <;> norm_num

/-- Test 1: all hypotheses of `exists_unique_polarization` hold together, also for an amplitude
that is not itself transverse-traceless. -/
example : (1 : ℝ) ≠ 0 ∧ hPlus + gaugeShift 1 ![1, 2, 3, 4] ∈ harmonicGauge 1 :=
  ⟨one_ne_zero, (add_gaugeShift_mem_iff 1 _ _).2 hPlus_mem⟩

/-- The non-vacuity witness is genuinely outside TT gauge: its trace is 10 and
`k^μ h_μ0 = -5`, while it remains in harmonic gauge by residual gauge invariance. -/
example : trace (eta * shiftedPlusWitness) = 10 ∧
    (kUp 1 ᵥ* shiftedPlusWitness) 0 = -5 := by
  rw [shiftedPlusWitness_entries]
  constructor
  · norm_num [trace, Fin.sum_univ_four, eta, diagonal_mul]
  · norm_num [vecMul, dotProduct, Fin.sum_univ_four, kUp]

/-- Test 2: lowering `k^μ = (2, 0, 0, 2)` with `η` gives `k_μ = (−2, 0, 0, 2)`. -/
example : kDown 2 = ![-2, 0, 0, 2] := by
  ext i; fin_cases i <;> simp [kDown, kUp, eta, mulVec_diagonal]

/-- Test 2: the wave vector is null. -/
example : kUp 2 ⬝ᵥ kDown 2 = 0 := by
  simp [kDown, kUp, eta, mulVec_diagonal, dotProduct, Fin.sum_univ_four]

/-- Test 2: `η` is its own inverse. -/
example : eta * eta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta]

/-- Test 2: `h₊` and `h×` are traceless. -/
example : trace (eta * hPlus) = 0 ∧ trace (eta * hCross) = 0 := by
  simp [trace, Fin.sum_univ_four, eta, diagonal_mul, hPlus, hCross]

/-- Test 2: `h₊` and `h×` are transverse: their time row vanishes and `k^μ h_μν = 0`. -/
example : (∀ ν, hPlus 0 ν = 0 ∧ hCross 0 ν = 0) ∧ kUp 1 ᵥ* hPlus = 0 ∧ kUp 1 ᵥ* hCross = 0 := by
  refine ⟨fun ν => ?_, ?_, ?_⟩
  · fin_cases ν <;> simp [hPlus, hCross]
  all_goals ext ν; fin_cases ν <;> simp [vecMul, dotProduct, Fin.sum_univ_four, kUp, hPlus, hCross]

/-- Test 3: entries of the gauge shift by `ξ = (1, 0, 0, 0)` at `ω = 1`. -/
example : gaugeShift 1 ![1, 0, 0, 0] 0 0 = -2 ∧ gaugeShift 1 ![1, 0, 0, 0] 0 3 = 1 ∧
    gaugeShift 1 ![1, 0, 0, 0] 1 1 = 0 := by
  have hk : kDown 1 = ![-1, 0, 0, 1] := by
    ext i; fin_cases i <;> simp [kDown, kUp, eta, mulVec_diagonal]
  simp only [gaugeShift, LinearMap.coe_mk, AddHom.coe_mk, hk]
  norm_num

/-- Test 4: a pure `h_tt` perturbation violates the harmonic gauge: `k^μ h̄_μ0 = 1/2`. -/
example : (kUp 1 ᵥ* traceReverse (diagonal ![1, 0, 0, 0])) 0 = 1 / 2 ∧
    diagonal ![1, 0, 0, 0] ∉ harmonicGauge 1 := by
  have h0 : (kUp 1 ᵥ* traceReverse (diagonal ![(1 : ℝ), 0, 0, 0])) 0 = 1 / 2 := by
    simp [vecMul, dotProduct, Fin.sum_univ_four, traceReverse, kUp, eta, trace,
      diagonal_mul_diagonal, diagonal_apply]
    norm_num
  refine ⟨h0, fun hmem => ?_⟩
  have := congrFun hmem.2 0
  rw [h0] at this
  norm_num at this

/-- Test 5: `h₊ + 2 h×` has TT coefficients `(1, 2)`, by uniqueness in the main theorem. -/
example (a b : ℝ) (ξ : Fin 4 → ℝ)
    (hξ : hPlus + (2 : ℝ) • hCross + gaugeShift 1 ξ = a • hPlus + b • hCross) : (a, b) = (1, 2) := by
  have hmem : hPlus + (2 : ℝ) • hCross ∈ harmonicGauge 1 :=
    add_mem hPlus_mem (Submodule.smul_mem _ 2 hCross_mem)
  obtain ⟨ab, -, huniq⟩ := exists_unique_polarization 1 one_ne_zero _ hmem
  rw [huniq (a, b) ⟨ξ, hξ⟩, huniq (1, 2) ⟨0, by simp [one_smul]⟩]

end Coelestis.GeneralRelativity.Test
