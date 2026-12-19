import Coelestis.QuantumFieldTheory.QEDPauliVillarsWard

set_option autoImplicit false

open Filter
open scoped Lorentz.Vector Topology

namespace Coelestis.QuantumFieldTheory

private noncomputable def qTest : Lorentz.Vector := Lorentz.Vector.basis (Sum.inr 0)

private lemma qTest_sq : qedPVQSq qTest = 1 := by
  simp [qedPVQSq, qTest, Lorentz.Vector.basis_apply, ite_pow]

/-- The Ward limit applies at a nonzero purely spatial momentum and positive
regulator masses, with the Feynman parameter at the midpoint. -/
example : Tendsto (fun Λ => ∑ i : Fin 1 ⊕ Fin 3,
      qTest i * qedPVPolarizationCutoff qTest i (Sum.inr 0) (1 / 4) 1 Λ)
    atTop (𝓝 0) := by
  apply qed_pv_ward
  · rw [qTest_sq]
    norm_num
  · norm_num

/-- The unsubtracted massless diagonal density is already nonzero in a
current direction perpendicular to the chosen momentum. -/
example : qedPVSpeciesDensity qTest (Sum.inr 1) (Sum.inr 1) 1 0 1 = 1 / 2 := by
  simp only [qedPVSpeciesDensity, qTest_sq]
  norm_num [qTest, Lorentz.Vector.basis_apply]

end Coelestis.QuantumFieldTheory
