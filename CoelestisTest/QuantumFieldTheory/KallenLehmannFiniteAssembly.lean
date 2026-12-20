import Coelestis.QuantumFieldTheory.KallenLehmannFiniteAssembly

set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
namespace Coelestis.QuantumFieldTheory

example {ι : Type*} [Fintype ι] (massSq : ι → ℝ≥0) (overlap : ι → ℂ)
    (q : ℝ) (hq : 0 < q) :
    0 ≤ finiteKLTwoPoint massSq overlap q :=
  finite_kl_two_point_nonneg massSq overlap q hq

example {ι : Type*} [Fintype ι] (massSq : ι → ℝ≥0) (overlap : ι → ℂ)
    (q : ℝ) (hq : 0 < q) :
    finiteKLTwoPoint massSq overlap q =
      ∫ s, (q + (s : ℝ))⁻¹ ∂(finiteMassSpectralMeasure massSq overlap) :=
  finite_kl_two_point_representation massSq overlap q hq

example {ι : Type*} [Fintype ι] (massSq : ι → ℝ≥0) (overlap : ι → ℂ) :
    ContinuousOn (finiteKLTwoPoint massSq overlap) (Set.Ioi 0) :=
  finite_kl_two_point_continuousOn massSq overlap

example :
    finiteKLTwoPoint (fun _ : Fin 2 => (1 : ℝ≥0))
      (fun i => if i = 0 then 1 else 0) 1 = 1 / 2 := by
  norm_num [finiteKLTwoPoint]

end Coelestis.QuantumFieldTheory
