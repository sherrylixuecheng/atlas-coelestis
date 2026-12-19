import Coelestis.AdvancedQuantum.RobinMultichannelPhase

open Coelestis.AdvancedQuantum


example : ((Finset.univ : Finset (Fin 2)).filter (fun _ => (0 : ℝ) < 1)).card = 2 := by
  simp
