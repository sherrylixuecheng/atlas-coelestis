import Coelestis.AMOPhysics.CoherentStates
import Coelestis.VibrationRotation.FranckCondon

/-!
# Tests for AM-12 · Coherent states

1. **The hypotheses can hold together**: for every `α` the coherent state `|α⟩` is an eigenvector
   of `a` and is normalized, so `eigenvector_photon_statistics` applies to it; any multiple of
   `|α⟩` is again an eigenvector.
2. **Known answer, vacuum**: `|0⟩` is the photon vacuum: `p₀ = 1`, `p₁ = 0`, mean `0`.
3. **Known answer, `|α| = 1`**: `p₀ = p₁ = e^{-1}`, `p₂ = e^{-1}/2`; for `α = i` the same numbers
   (only `|α|` matters).
4. **Known answer, `|α|² = 2`**: `p₁ = 2 e^{-2}` and the mean photon number is `2`.
5. **Not an eigenvector**: the one-photon number state `|1⟩` is not an eigenvector of `a` with
   eigenvalue `1` (it is not a multiple of a coherent state).
6. **Consistency with VR-08**: the Franck–Condon factors of a displacement `d` are the photon
   statistics of the coherent state with `α = -d/√2`.
-/

namespace Coelestis.AMOPhysics.Test

open BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Test 1: `|α⟩` satisfies both hypotheses of `eigenvector_photon_statistics`. -/
example (α : ℂ) : annihilate () (coherentState α) = α • coherentState α ∧
    HasSum (fun n : ℕ => ‖(coherentState α).coeff (Finsupp.single () n)‖ ^ 2) 1 :=
  ⟨annihilate_coherentState α, photonProb_hasSum_one α⟩

/-- Test 1 (continued): applying `eigenvector_photon_statistics` to the witness. -/
example (α : ℂ) (n : ℕ) : ‖(coherentState α).coeff (Finsupp.single () n)‖ ^ 2 =
    Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial := by
  rw [eigenvector_photon_statistics α _ (annihilate_coherentState α) (photonProb_hasSum_one α),
    photonProb_eq_poisson]

/-- Test 1 (continued): `3 i |α⟩` is an eigenvector with eigenvalue `α`. -/
example (α : ℂ) : annihilate () ((3 * Complex.I) • coherentState α) =
    α • ((3 * Complex.I) • coherentState α) :=
  (annihilate_eigenvector_iff α _).mpr ⟨_, rfl⟩

/-- Test 2a: the vacuum has no photons with certainty. -/
example : photonProb 0 0 = 1 ∧ photonProb 0 1 = 0 := by
  constructor <;> rw [photonProb_eq_poisson] <;> norm_num

/-- Test 2b: mean photon number of the vacuum is `0`. -/
example : HasSum (fun n : ℕ => (n : ℝ) * photonProb 0 n) 0 := by
  simpa using photonProb_mean 0

/-- Test 3a: for `α = 1`, `p₀ = p₁ = e^{-1}` and `p₂ = e^{-1}/2`. -/
example : photonProb 1 0 = Real.exp (-1) ∧ photonProb 1 1 = Real.exp (-1) ∧
    photonProb 1 2 = Real.exp (-1) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [photonProb_eq_poisson] <;> norm_num [Nat.factorial]

/-- Test 3b: `α = i` gives the same distribution as `α = 1`. -/
example (n : ℕ) : photonProb Complex.I n = photonProb 1 n := by
  rw [photonProb_eq_poisson, photonProb_eq_poisson]; simp

/-- Test 4: for `α = 1 + i`, `|α|² = 2`, `p₁ = 2 e^{-2}` and the mean photon number is `2`. -/
example : photonProb (1 + Complex.I) 1 = 2 * Real.exp (-2) ∧
    HasSum (fun n : ℕ => (n : ℝ) * photonProb (1 + Complex.I) n) 2 := by
  have h : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
  refine ⟨?_, ?_⟩
  · rw [photonProb_eq_poisson, h]; norm_num; ring
  · simpa [h] using photonProb_mean (1 + Complex.I)

/-- Test 5: the number state `|1⟩` is not an eigenvector of `a` with eigenvalue `1`. -/
example : annihilate () (single (Finsupp.single () 1) (1 : ℂ)) ≠
    (1 : ℂ) • single (Finsupp.single () 1) (1 : ℂ) := by
  intro h
  have := congrArg (fun φ : FormalFock Unit ℂ => φ.coeff (Finsupp.single () 0)) h
  simp [coeff_annihilate, coeff_single, sqrtC] at this
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) this.symm

/-- Test 6: VR-08's Franck–Condon factors are the coherent-state distribution at `α = -d/√2`. -/
example (d : ℝ) (n : ℕ) :
    Coelestis.VibrationRotation.fcFactor d n = photonProb ((-(d / Real.sqrt 2) : ℝ) : ℂ) n := by
  have h : ‖(((-(d / Real.sqrt 2) : ℝ)) : ℂ)‖ ^ 2 = Coelestis.VibrationRotation.huangRhys d := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Coelestis.VibrationRotation.huangRhys]
  rw [Coelestis.VibrationRotation.fcFactor_eq_poisson, photonProb_eq_poisson, h]

end Coelestis.AMOPhysics.Test
