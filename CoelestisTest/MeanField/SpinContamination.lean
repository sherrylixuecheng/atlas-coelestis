import Coelestis.MeanField.SpinContamination

namespace CoelestisTest.MeanField

open Coelestis.MeanField QM.ManyBody Matrix

/-- One doubly occupied spatial orbital has zero spin Casimir expectation. This also
witnesses the block hypotheses on a determinant with both spin sectors occupied. -/
example : uhfSpinSquaredExpectation (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) 0
    (slaterState 1 Finset.univ) = 0 := by
  let a : Fin 1 → Fin 2 := fun _ => 0
  let b : Fin 1 → Fin 2 := fun _ => 1
  let orbital : Fin 1 → Fin 1 → ℂ := fun _ _ => 1
  have hu : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := one_mem _
  have hγ : rdm1 (slaterState 1 Finset.univ : Fock 2) = 1 := by
    rw [slaterState, rdm1_modeRotOp hu, rdm1_single]
    simp
  have ha : Function.Injective a := fun _ _ _ => Subsingleton.elim _ _
  have h := uhf_spin_squared a b ha hu Finset.univ orbital orbital
    (by intro i j; simp [hγ, a, orbital])
    (by intro i j; simp [hγ, b, orbital])
    (by intro i j; simp [hγ, a, b])
    (by intro i j; simp [hγ, a, b])
    (by intro y; simp [orbital])
  simpa [a, b, orbital] using h

end CoelestisTest.MeanField
