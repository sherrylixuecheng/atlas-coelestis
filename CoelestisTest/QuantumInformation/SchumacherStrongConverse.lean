import Coelestis.QuantumInformation.SchumacherStrongConverse

open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
namespace Coelestis.QuantumInformation

example {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : PMF ι) (n : ℕ) :
    (∑ x : Fin n → ι, ∏ j, (p (x j)).toReal) = 1 := by
  simpa using schumacher_weight_sum p (n := n) Finset.univ

/-- The uniform qutrit source, each letter with probability `1/3`. -/
private noncomputable def unif3 : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => 3⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Known answer: for the uniform qutrit source, the block string `(0, 2)` has
product weight `1/9`, which the theorem identifies with its product-measure mass. -/
example : (Measure.pi (fun _ : Fin 2 => unif3.toMeasure)).real
    (({![0, 2]} : Finset (Fin 2 → Fin 3)) : Set (Fin 2 → Fin 3)) = 1 / 9 := by
  rw [← schumacher_weight_sum]
  simp [unif3, PMF.ofFintype_apply, Fin.prod_univ_two]
  norm_num

end Coelestis.QuantumInformation
