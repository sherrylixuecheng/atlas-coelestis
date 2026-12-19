import Coelestis.Microstructure.ToroidalMeanSides

open scoped BigOperators

namespace Coelestis.Microstructure.Test

-- The incidence counts of the toroidal map whose two vertices share three
-- edges, with one face whose boundary traverses all six edge sides.
example : (∑ _f : Fin 1, (6 : ℝ)) / Fintype.card (Fin 1) = 6 :=
  toroidal_mean_sides (F := Fin 1) (fun _ => 6) 2 3
    (by norm_num) (by decide) (by decide)

end Coelestis.Microstructure.Test
