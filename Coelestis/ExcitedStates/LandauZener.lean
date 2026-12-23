import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# ES-09 · Landau–Zener survival probability from a supplied asymptotic amplitude

The theorem takes a complex function `amplitude` of time and a real phase,
assumes that the phase-corrected amplitude tends to exp(−π V²/(ℏ|α|)) as
t → +∞ for positive ℏ and nonzero slope α, and concludes that |amplitude|²
tends to exp(−2π V²/(ℏ|α|)). No two-level Hamiltonian or Schrödinger equation
is formalized: `amplitude` need not solve any equation, and the Landau–Zener
value of its limit is a hypothesis. The physical reading is the two-state sweep
with diabatic energies ±αt/2 and constant real coupling V, where this limit is
the survival probability in the incoming diabatic channel for unit incoming
occupation. The derivation of the amplitude limit from the time-dependent
Schrödinger equation, finite sweeps, and repeated passages are outside the statement.
-/

open Filter
open scoped Topology

namespace Coelestis.ExcitedStates

/-- The dimensionless parameter for a sweep with diabatic energy difference αt. -/
noncomputable def landauZenerParameter (hbar sweep coupling : ℝ) : ℝ :=
  coupling ^ 2 / (hbar * |sweep|)

/-- The asymptotic survival probability in the incoming diabatic channel, given its
phase-corrected outgoing scattering amplitude. -/
theorem landauZener_survival_probability
    {hbar sweep coupling : ℝ} (hHbar : 0 < hbar) (hSweep : sweep ≠ 0)
    (amplitude : ℝ → ℂ) (phase : ℝ → ℝ)
    (hScattering : Tendsto
      (fun t => Complex.exp (((-phase t : ℝ) : ℂ) * Complex.I) * amplitude t)
      atTop (𝓝 ((Real.exp (-Real.pi * landauZenerParameter hbar sweep coupling) : ℝ) : ℂ))) :
    Tendsto (fun t => Complex.normSq (amplitude t)) atTop
      (𝓝 (Real.exp (-2 * Real.pi * coupling ^ 2 / (hbar * |sweep|)))) := by
  have hPhase (t : ℝ) :
      Complex.normSq
        (Complex.exp (((-phase t : ℝ) : ℂ) * Complex.I) * amplitude t) =
          Complex.normSq (amplitude t) := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  have hProbability := (Continuous.tendsto Complex.continuous_normSq _).comp hScattering
  have hExponent :
      -Real.pi * landauZenerParameter hbar sweep coupling +
          (-Real.pi * landauZenerParameter hbar sweep coupling) =
        -2 * Real.pi * coupling ^ 2 / (hbar * |sweep|) := by
    have hDenom : hbar * |sweep| ≠ 0 := (mul_pos hHbar (abs_pos.mpr hSweep)).ne'
    unfold landauZenerParameter
    field_simp
    ring
  simpa only [Function.comp_def, hPhase, Complex.normSq_ofReal, ← Real.exp_add, hExponent]
    using hProbability

end Coelestis.ExcitedStates
