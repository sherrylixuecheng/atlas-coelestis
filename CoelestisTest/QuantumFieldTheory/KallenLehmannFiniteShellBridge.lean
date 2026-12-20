import Coelestis.QuantumFieldTheory.KallenLehmannFiniteShellBridge
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
namespace Coelestis.QuantumFieldTheory
#check finite_kl_shell_pole_bridge
example {ι : Type*} [Fintype ι] (massSq : ι → ℝ≥0) (overlap : ι → ℂ)
    (q : ℝ) (hq : 0 < q) (P : Prop) (hP : P) :
    (finiteKLTwoPoint massSq overlap q =
      ∫ s, (q + (s : ℝ))⁻¹ ∂(finiteMassSpectralMeasure massSq overlap)) ∧ P := by
  exact finite_kl_shell_pole_bridge massSq overlap q hq P hP
end Coelestis.QuantumFieldTheory
