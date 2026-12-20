import CoelestisStatements.QuantumFieldTheory.LSZTimeSpectralReduction
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-- QF-07 parent assembly: positive-time damping gives the shell multiplier used in reduction. -/
theorem lsz_parent_assembly (m ε s : ℝ) (he : 0 < ε) :
    (ε : ℂ) * (∫ t : ℝ in Set.Ioi 0, Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t)) = lszShellKernel m ε s := by
  exact lsz_damped_plane_wave m ε s he
end Coelestis.QuantumFieldTheory
