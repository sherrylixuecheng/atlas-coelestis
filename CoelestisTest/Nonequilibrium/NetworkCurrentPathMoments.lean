import Coelestis.Nonequilibrium.NetworkCurrentPathMoments

open Coelestis.Nonequilibrium
open scoped BigOperators

example (n : ℕ) :
    networkPathExpectation (fun _ _ : Unit => 1) (fun _ => 1) (fun _ _ => 0)
      n (fun _ s => s ^ 2) = 0 := by
  simpa using (network_path_corrected_moments (fun _ _ : Unit => 1)
    (fun _ => 1) (fun _ _ => 0) (by simp) (by simp) (by simp) n).2
