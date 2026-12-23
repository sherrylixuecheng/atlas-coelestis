import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# AM-28 · Fano profile of an effective single resonance

The direct and resonant excitation pathways lead to the same final channel.
After dividing by the nonzero constant direct amplitude and expressing detuning
as `ε = (E − Eᵣ)/(Γ/2)` with positive width, the amplitude is
`1 + r/(ε + i)` for a constant dimensionless complex pole residue `r`.
The real-`q` Fano case uses `Im r = −1` and `q = Re r`. Combining the two amplitudes
over their common denominator and taking the modulus squared yields the profile
and identifies the exact condition for destructive interference.

The pole model and the real-`q` condition are inputs. Deriving them by diagonalizing
the discrete-state/continuum Hamiltonian, including its level shift and dipole
matrix elements, is outside this module.
-/

namespace Coelestis.AMOPhysics

/-- The dimensionless amplitude after division by the direct amplitude. -/
noncomputable def fanoAmplitude (ε : ℝ) (r : ℂ) : ℂ :=
  1 + r / ((ε : ℂ) + Complex.I)

/-- The normalized excitation intensity in the effective one-pole model. -/
noncomputable def fanoIntensity (ε : ℝ) (r : ℂ) : ℝ :=
  Complex.normSq (fanoAmplitude ε r)

private theorem fanoIntensity_formula (ε : ℝ) (r : ℂ) :
    fanoIntensity ε r = ((ε + r.re) ^ 2 + (1 + r.im) ^ 2) / (1 + ε ^ 2) := by
  have hDen : (ε : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  unfold fanoIntensity fanoAmplitude
  rw [← div_self hDen, ← add_div, Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_add, add_zero]
  ring

/-- When the imaginary part of the normalized residue is `−1`,
the intensity has the Fano profile with asymmetry parameter `r.re`. -/
theorem fano_line_shape (ε : ℝ) (r : ℂ) (hPhase : r.im = -1) :
    fanoIntensity ε r = (r.re + ε) ^ 2 / (1 + ε ^ 2) := by
  rw [fanoIntensity_formula, hPhase]
  simp [add_comm ε r.re]

/-- Exact cancellation requires the real-`q` condition and occurs
only at reduced detuning `−r.re`. -/
theorem fano_intensity_zero_iff (ε : ℝ) (r : ℂ) :
    fanoIntensity ε r = 0 ↔ ε = -r.re ∧ r.im = -1 := by
  have hDen : 1 + ε ^ 2 ≠ 0 := by positivity
  rw [fanoIntensity_formula, div_eq_zero_iff, or_iff_left hDen]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (ε + r.re), sq_nonneg (1 + r.im)]
  · rintro ⟨hDetuning, hPhase⟩
    simp [hDetuning, hPhase]

end Coelestis.AMOPhysics
