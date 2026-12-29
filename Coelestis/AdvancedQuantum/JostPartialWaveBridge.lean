import Coelestis.AdvancedQuantum.JostPartialWaveOne
import Coelestis.AdvancedQuantum.JostPartialWaveL

/-!
# QA-07 · The general `ℓ`-wave Jost function at `ℓ = 1` is the explicit `ℓ = 1` Jost function

**Theory.** QA-07 has two chains for higher partial waves: the explicit `ℓ = 1` chain
(`JostPartialWaveOne`, `…Zeros`, `…HighEnergy`, `jostFunction1_threshold`, `jostFunction1_levinson_unconditional`) and the general chain for every
`ℓ ≥ 1` (`JostPartialWaveL`, QA-07.8–QA-07.20). This module shows that at `ℓ = 1` they describe
the same function: `jostFunctionL 1 R V k = jostFunction1 R V k` for every `R`, `V` and `k`.
So QA-07.20 at `ℓ = 1` and `jostFunction1_levinson_unconditional` count the same zero set.

**Setting and assumptions.** None: the identity holds for every `R : ℝ`, `V : ℝ → ℂ` and `k : ℂ`,
because both functions are built from the same formulas.

**Proof sketch.** At `ℓ = 1` the kernel `t(1 - t^{2ℓ+1})/(2ℓ+1)` is `(t - t⁴)/3`, so the Picard terms,
the reduced regular solution and its derivative coincide termwise; hence so do `φ_ℓ` and `φ_ℓ'`.
With `a₀(3/2) = a₁(3/2) = 1` (DLMF 10.49.1) the Riccati–Hankel solution `f_ℓ` and its derivative are
`e^{ikr}(k + i/r)` and `e^{ikr}(ik² - k/r - i/r²)`, and the normalisation `(2ℓ+1) a_ℓ i^ℓ` is `3i`.

**Not covered.** Nothing beyond the identity; it adds no scientific claim of its own and is not
numbered.

Catalogue: QA-07 (unnumbered bridge between `jostFunction1_threshold`, `jostFunction1_levinson_unconditional` and QA-07.8–QA-07.20).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.AdvancedQuantum

private lemma bridge_kernel (t : ℝ) : pwlKernel 1 t = pw1Kernel t := by
  simp only [pwlKernel, pw1Kernel]
  norm_num

private lemma bridge_term (W : ℝ → ℂ) (n : ℕ) : pwlTerm 1 W n = pw1Term W n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext E r
    simp only [pwlTerm, pw1Term, ih, bridge_kernel]

private lemma bridge_reduced (W : ℝ → ℂ) (E : ℂ) (r : ℝ) :
    pwlReduced 1 W E r = pw1Reduced W E r := by
  simp only [pwlReduced, pw1Reduced, bridge_term]

private lemma bridge_reducedDeriv (W : ℝ → ℂ) (E : ℂ) (r : ℝ) :
    pwlReducedDeriv 1 W E r = pw1ReducedDeriv W E r := by
  simp only [pwlReducedDeriv, pw1ReducedDeriv, bridge_reduced]

private lemma bridge_regular (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) :
    regularSolutionL 1 R V k r = regularSolution1 R V k r := by
  simp only [regularSolutionL, regularSolution1, bridge_reduced]

private lemma bridge_regularDeriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) :
    regularSolutionLDeriv 1 R V k r = regularSolution1Deriv R V k r := by
  simp only [regularSolutionLDeriv, regularSolution1Deriv, bridge_reduced, bridge_reducedDeriv]
  push_cast
  ring

private lemma bridge_rhCoeff : rhCoeff 1 0 = 1 ∧ rhCoeff 1 1 = 1 := by
  refine ⟨?_, ?_⟩ <;> simp [rhCoeff, Nat.factorial]

private lemma bridge_exterior (k : ℂ) (r : ℝ) : riccatiHankel 1 k r = exteriorSolution1 k r := by
  simp only [riccatiHankel, exteriorSolution1, Finset.sum_range_succ, Finset.sum_range_zero,
    bridge_rhCoeff.1, bridge_rhCoeff.2]
  simp only [div_eq_mul_inv]
  ring

private lemma bridge_exteriorDeriv (k : ℂ) (r : ℝ) :
    riccatiHankelDeriv 1 k r = exteriorSolution1Deriv k r := by
  simp only [riccatiHankelDeriv, exteriorSolution1Deriv, Finset.sum_range_succ,
    Finset.sum_range_zero, bridge_rhCoeff.1, bridge_rhCoeff.2]
  simp only [div_eq_mul_inv]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Bridge (unnumbered).** At `ℓ = 1` the general `ℓ`-wave Jost function of `JostPartialWaveL`
equals the explicit `ℓ = 1` Jost function of `JostPartialWaveOne`, for every `R`, `V` and `k`. -/
theorem jostFunctionL_one (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    jostFunctionL 1 R V k = jostFunction1 R V k := by
  simp only [jostFunctionL, jostFunction1, bridge_regular, bridge_regularDeriv, bridge_exterior,
    bridge_exteriorDeriv, bridge_rhCoeff.2]
  norm_num

end Coelestis.AdvancedQuantum
