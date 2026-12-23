import Coelestis.CondensedMatter.BetheLineHamiltonian

/-! # CD-04 · A blocked pair on the line and a one-magnon known answer -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example : ((0 : Fin 2), (1 : Fin 2)) ∈
    betheLineContacts (fun i : Fin 2 => (i.val : ℤ)) := by
  norm_num [betheLineContacts]

example :
    betheLineHamiltonian (fun y : Fin 1 → ℤ => (y 0 : ℂ)^2) (fun _ => 0) = 2 := by
  have h : betheLineContacts (fun _ : Fin 1 => (0 : ℤ)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i, j⟩ h
    have h' : (0 : ℤ) = 0 + 1 := ((Finset.mem_filter.mp h).2).2
    omega
  norm_num [betheLineHamiltonian, h, Fin.sum_univ_one]

end Coelestis.CondensedMatter

namespace BLTest
open Coelestis.CondensedMatter

-- Two magnons z = (2, 3) at separated sites (0, 5): eigenvalue (2 + 1/2 - 2) + (3 + 1/3 - 2) = 11/6.
example : betheLineHamiltonian (betheBulkWave ![2, 3] (betheScatteringAmplitude ![2, 3])) ![0, 5] =
    11 / 6 * betheBulkWave ![2, 3] (betheScatteringAmplitude ![2, 3]) ![0, 5] := by
  rw [bethe_line_hamiltonian_wave ![2, 3] (fun i => by fin_cases i <;> norm_num) ![0, 5]]
  congr 1
  simp [Fin.sum_univ_two]
  norm_num

end BLTest
