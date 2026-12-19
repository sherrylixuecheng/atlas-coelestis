import Coelestis.SolidElectronic.WannierDiscreteChernObstruction

open Coelestis.SolidElectronic Matrix QM.Finite

-- The constant rank-one frame has trivial links for arbitrary grid steps.
example {K : Type*} [AddCommGroup K] [Fintype K] (x y : K) :
    latticeChernNumber (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x y = 0 := by
  apply lattice_chern_zero_of_small_link_phases <;>
    intro k <;>
    simp [overlapLink] <;> positivity
