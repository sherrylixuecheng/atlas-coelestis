import Coelestis.Spectroscopy.FermiGoldenRule

/-!
# Tests for SP-05 · Fermi golden rule

1. **Known answer for the definition**: at resonance the first-order amplitude is
   `c(t) = V t/(iħ)`, read off directly from the integral (no use of the theorems).
2. **Known answer, off resonance**: with `ħ = 1`, `V = 1`, `ω = π`, `t = 1`,
   `|c|² = 4 sin²(π/2)/π² = 4/π²`.
3. **Known answer for the kernel**: `∫ sin²ω/ω² dω = π` (SP-05.5 at `t = 2`).
4. **The Dyson hypotheses can hold together**: on `H = ℂ` with `H₀ = 0`, `ħ = 1` and `V = 1`
   the vector `1` is an eigenvector, and the first Dyson term is `t/i = −i t`.
5. **The golden-rule hypotheses can hold together**: a Gaussian density of states
   `ρ(E) = e^{−E²}` and a constant coupling `V = 1` are integrable and continuous, and the rate
   tends to `2π/ħ · 1 · ρ(0) = 2π` for `ħ = 1`.
-/

namespace Coelestis.Spectroscopy.Test

open MeasureTheory Real Filter
open scoped Topology

/-- Known answer: at resonance `c(t) = V t / (iħ)`. -/
example (hbar t : ℝ) (V : ℂ) :
    firstOrderAmplitude hbar V 0 t = V * t / (Complex.I * hbar) := by
  simp [firstOrderAmplitude]
  rcases eq_or_ne (hbar : ℂ) 0 with h | h
  · simp [h]
  · field_simp
    rw [Complex.I_sq]
    ring

/-- Known answer off resonance: `|c|² = 4/π²` for `ħ = V = t = 1`, `ω = π`. -/
example : ‖firstOrderAmplitude 1 1 π 1‖ ^ 2 = 4 / π ^ 2 := by
  rw [normSq_firstOrderAmplitude_of_ne 1 1 Real.pi_ne_zero 1]
  simp [Real.sin_pi_div_two]

/-- Known answer: `∫ sin²ω / ω² dω = π`. -/
example : ∫ ω : ℝ, Real.sin ω ^ 2 / ω ^ 2 = π := by
  have h := integral_sin_sq_div_sq 2
  simp only [mul_div_assoc, div_self (two_ne_zero : (2:ℝ) ≠ 0), mul_one, abs_two] at h
  simpa using h

/-- A free system on `ℂ` with `H₀ = 0` and `ħ = 1`. -/
private noncomputable def trivialSystem : QuantumTheory.LinearResponse.BoundedFreeSystem ℂ where
  hamiltonian := ⟨0, IsSelfAdjoint.zero _⟩
  hbar := 1
  hbar_pos := one_pos

/-- Non-vacuity of SP-05.1: the eigenvector hypotheses hold and the first Dyson term is `−i t`. -/
example (t : ℝ) :
    inner ℂ (1 : ℂ)
        (QuantumTheory.LinearResponse.timeDependentPropagatorFirstVariation
          (QuantumTheory.LinearResponse.freePropagatorGroup trivialSystem) trivialSystem.hbar
          (fun _ => ContinuousLinearMap.id ℂ ℂ) t 1) = -(Complex.I * t) := by
  rw [dysonFirstVariation_eq_firstOrderAmplitude trivialSystem 1 1 0 0
    (by simp [trivialSystem]) (by simp [trivialSystem])]
  simp [firstOrderAmplitude, trivialSystem]

/-- Non-vacuity of SP-05.7: a Gaussian density of states and a constant coupling. -/
example :
    Tendsto
      (fun t : ℝ => (1 / t) * ∫ E : ℝ,
        ‖firstOrderAmplitude 1 ((fun _ => (1 : ℂ)) E) (E / 1) t‖ ^ 2 * Real.exp (-E ^ 2))
      atTop (𝓝 (2 * π)) := by
  have hInt : Integrable (fun E : ℝ => ‖(fun _ => (1 : ℂ)) E‖ ^ 2 * Real.exp (-E ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h := fermi_golden_rule one_pos (fun _ => (1 : ℂ)) (fun E => Real.exp (-E ^ 2)) hInt
    continuousAt_const (by fun_prop) (fun E => le_of_lt (Real.exp_pos _))
  simpa using h

end Coelestis.Spectroscopy.Test
