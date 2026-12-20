import Coelestis.QuantumFieldTheory.LSZTimeSpectralReduction
namespace Coelestis.QuantumFieldTheory
set_option autoImplicit false
 theorem lsz_parent_assembly (m ε s : ℝ) (he : 0 < ε) :
    (ε : ℂ) * (∫ t : ℝ in Set.Ioi 0, Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t)) = lszShellKernel m ε s :=
  lsz_damped_plane_wave m ε s he
end Coelestis.QuantumFieldTheory
