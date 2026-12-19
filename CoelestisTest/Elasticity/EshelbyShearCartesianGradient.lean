import Coelestis.Elasticity.EshelbyShearCartesianGradient

open Coelestis.Elasticity


example (E : Fin 3 → Fin 3 → ℝ) (F : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    eshelbyShearDisplacement E F (fun _ => 0) x i =
      F (eshelbyShearRadiusSq x) * eshelbyShearLinear E x i := by
  simp [eshelbyShearDisplacement]
