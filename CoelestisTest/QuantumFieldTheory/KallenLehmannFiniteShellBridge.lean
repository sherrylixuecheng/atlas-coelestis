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

/-- Two mass shells `m² = (1, 4)` with overlaps `(1, 2i)` at Euclidean momentum `q = 2`.
Known answer: `|1|²/(2 + 1) + |2i|²/(2 + 4) = 1/3 + 2/3 = 1`, which the bridge identifies with
the spectral integral. -/
example : (∫ s, ((2 : ℝ) + (s : ℝ))⁻¹ ∂(finiteMassSpectralMeasure (![1, 4] : Fin 2 → ℝ≥0)
    (![1, 2 * Complex.I] : Fin 2 → ℂ))) = 1 := by
  rw [← (finite_kl_shell_pole_bridge (![1, 4] : Fin 2 → ℝ≥0) (![1, 2 * Complex.I] : Fin 2 → ℂ)
    2 two_pos True trivial).1]
  simp [finiteKLTwoPoint, Fin.sum_univ_two]
  norm_num

end Coelestis.QuantumFieldTheory
