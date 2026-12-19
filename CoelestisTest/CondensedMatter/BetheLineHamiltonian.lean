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
