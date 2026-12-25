import Coelestis.QuantumFieldTheory.LSZTimeSpectralReduction

/-!
# Tests for QF-07 · time-domain source of the external spectral pole

**Witness.** `lsz_time_amputation` with the spectral measure `δ₂` (a single state of mass
`2`), switching kernel `V ≡ 3`, pole mass `m = 1` and damping `ε = 1`: the measurability,
integrability and positivity hypotheses all hold.

**Known answers.** The amputated transform equals `3 · K(1, 1, 2)` with the shell kernel
`K(m, ε, s) = iε/(m + iε − s)`, here `K(1, 1, 2) = i/(i − 1) = (1 − i)/2`; an on-shell damped
plane wave (`m = s = 2`, `ε = 1`) has unit residue `K(2, 1, 2) = 1`.
-/

open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory.LSZTimeSpectralReductionTest

open Coelestis.QuantumFieldTheory

private lemma kernel_off_shell : lszShellKernel 1 1 2 = (1 - Complex.I) / 2 := by
  have hne : ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I - ((2 : ℝ) : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [lszShellKernel, div_eq_iff hne]
  push_cast
  linear_combination ((1 : ℂ) / 2) * Complex.I_sq

/-- **Witness and known answer.** Amputation against a one-state spectral measure. -/
example : ((1 : ℝ) : ℂ) * (∫ t : ℝ in Ioi 0, ∫ s, (fun _ => (3 : ℂ)) s *
      Complex.exp ((Complex.I * (((1 : ℝ) : ℂ) - s) - ((1 : ℝ) : ℂ)) * t)
        ∂(Measure.dirac (2 : ℝ))) = 3 * ((1 - Complex.I) / 2) := by
  rw [lsz_time_amputation (Measure.dirac (2 : ℝ)) (fun _ => (3 : ℂ)) measurable_const
    (integrable_const _) 1 1 one_pos, integral_dirac, kernel_off_shell]

/-- **Known answer.** An on-shell damped plane wave has unit amputated residue. -/
example : ((1 : ℝ) : ℂ) * (∫ t : ℝ in Ioi 0,
      Complex.exp ((Complex.I * (((2 : ℝ) : ℂ) - ((2 : ℝ) : ℂ)) - ((1 : ℝ) : ℂ)) * t)) = 1 := by
  rw [lsz_damped_plane_wave 2 1 2 one_pos, lszShellKernel]
  simp [Complex.I_ne_zero]

end Coelestis.QuantumFieldTheory.LSZTimeSpectralReductionTest
