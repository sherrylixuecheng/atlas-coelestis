import Coelestis.CondensedMatter.TKNNFermiProjectorAssembly

/-!
# CD-12 · Fermi-cutoff convention checks

For the two-dimensional zero Hamiltonian, the cutoff above the spectrum fills
both states, and the cutoff at the spectrum excludes both states.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example : tknnFermiProjector 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  unfold tknnFermiProjector
  rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = algebraMap ℝ _ 0 from (map_zero _).symm,
    cfc_algebraMap]
  norm_num

example : tknnFermiProjector 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  unfold tknnFermiProjector
  conv_lhs =>
    arg 2
    rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = algebraMap ℝ _ 0 from (map_zero _).symm]
  rw [cfc_algebraMap]
  simp

end Coelestis.CondensedMatter
