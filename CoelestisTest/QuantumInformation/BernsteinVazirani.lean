import Coelestis.QuantumInformation.BernsteinVazirani

/-!
# QI-21 · Tests for the Bernstein–Vazirani algorithm

The theorems have no hypotheses beyond the choice of `n` and the hidden string `s`, so every
instance is a non-vacuity witness; here `n = 3`, `s = 101`. Known answers for the definitions:
`s · 111 = 0` and `s · 100 = 1` in `ZMod 2`, so the phase oracle multiplies `|111⟩` by `+1` and
`|100⟩` by `−1`; a single-qubit Hadamard entry `⟨1|H|1⟩ = −1/√2`; the standard oracle sends
`|100⟩|0⟩` to `|100⟩|1⟩`. The circuit output for `s = 101` is `|101⟩`: outcome `101` has
probability `1` and outcome `000` probability `0`, for both the phase and the standard oracle.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Matrix

private def s₀ : Fin 3 → ZMod 2 := ![1, 0, 1]

example : s₀ ⬝ᵥ ![1, 1, 1] = 0 := by decide

example : s₀ ⬝ᵥ ![1, 0, 0] = 1 := by decide

example : bvSign 1 = -1 := by simp [bvSign]

/-- Phase oracle known answers. -/
example : bvPhaseOracle (fun x => s₀ ⬝ᵥ x) *ᵥ bvKet ![1, 0, 0] = -bvKet ![1, 0, 0] := by
  funext y
  have h : s₀ ⬝ᵥ ![1, 0, 0] = 1 := by decide
  by_cases hy : y = ![1, 0, 0]
  · subst hy
    simp [bvPhaseOracle, bvKet, Matrix.mulVec_diagonal, h, bvSign]
  · simp [bvPhaseOracle, bvKet, Matrix.mulVec_diagonal, hy]

example : bvPhaseOracle (fun x => s₀ ⬝ᵥ x) *ᵥ bvKet ![1, 1, 1] = bvKet ![1, 1, 1] := by
  funext y
  have h : s₀ ⬝ᵥ ![1, 1, 1] = 0 := by decide
  by_cases hy : y = ![1, 1, 1]
  · subst hy
    simp [bvPhaseOracle, bvKet, Matrix.mulVec_diagonal, h, bvSign]
  · simp [bvPhaseOracle, bvKet, Matrix.mulVec_diagonal, hy]

/-- Single-qubit Hadamard entry `⟨1|H|1⟩ = −1/√2`. -/
example : bvHadamard 1 ![1] ![1] = -1 / (Real.sqrt 2 : ℂ) := by
  have h : (![1] : Fin 1 → ZMod 2) ⬝ᵥ ![1] = 1 := by decide
  simp [bvHadamard, h, bvSign, neg_div]

/-- Standard oracle: `|100⟩|0⟩ ↦ |100⟩|1⟩` for `f = s₀ · _`. -/
example : bvStandardOracle (fun x => s₀ ⬝ᵥ x) *ᵥ bvKet (![1, 0, 0], 0)
    = bvKet (![1, 0, 0], 1) := by
  rw [bvStandardOracle_ket]
  congr 2

/-- The phase-oracle circuit returns `|101⟩`. -/
example : bvOutput (fun x => s₀ ⬝ᵥ x) = bvKet ![1, 0, 1] :=
  bernsteinVazirani_phase s₀

example : Complex.normSq (bvOutput (fun x => s₀ ⬝ᵥ x) ![1, 0, 1]) = 1 := by
  rw [bernsteinVazirani_phase_prob]
  rfl

example : Complex.normSq (bvOutput (fun x => s₀ ⬝ᵥ x) ![0, 0, 0]) = 0 := by
  rw [bernsteinVazirani_phase_prob]
  simp [s₀]

/-- The standard circuit with `|−⟩` ancilla returns `|101⟩ ⊗ |−⟩`, outcome `101` with
probability `1`. -/
example : ∑ b : ZMod 2, Complex.normSq (bvStandardOutput (fun x => s₀ ⬝ᵥ x) (![1, 0, 1], b))
    = 1 := by
  rw [bernsteinVazirani_standard_prob]
  rfl

/-- `H^⊗3` is unitary. -/
example : bvHadamard 3 ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ := bvHadamard_mem_unitaryGroup 3

end Coelestis.QuantumInformation.Test
