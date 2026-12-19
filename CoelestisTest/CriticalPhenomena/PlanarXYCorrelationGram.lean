import Coelestis.CriticalPhenomena.PlanarXYCorrelationGram

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example :
    (Matrix.of fun _ _ : Unit => planarXYCorrelation 0 0 (0, 0) (0, 0)).PosSemidef :=
  planarXY_correlation_gram 0 0 (fun _ => (0, 0))
