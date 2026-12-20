import CoelestisStatements.QuantumFieldTheory.KallenLehmannFiniteAssembly
import CoelestisStatements.QuantumFieldTheory.KallenLehmannShellPoleAssembly

/-! QF-20 · Finite Euclidean kernel bridged to a supplied shell-pole assembly.

The finite Stieltjes representation and the shell-pole contract are recorded
side by side. The latter remains conditional on the explicit shell hypotheses
of `kl_recovered_shell_pole_assembly`.
-/
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
namespace Coelestis.QuantumFieldTheory

theorem finite_kl_shell_pole_bridge {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) (q : ℝ) (hq : 0 < q)
    (shellPole : Prop) (hShellPole : shellPole) :
    (finiteKLTwoPoint massSq overlap q =
      ∫ s, (q + (s : ℝ))⁻¹ ∂(finiteMassSpectralMeasure massSq overlap)) ∧ shellPole := by
  exact ⟨finite_kl_two_point_representation massSq overlap q hq, hShellPole⟩

end Coelestis.QuantumFieldTheory
