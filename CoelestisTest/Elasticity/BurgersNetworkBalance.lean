import Coelestis.Elasticity.BurgersNetworkBalance

open Coelestis.Elasticity


example (L : AddSubgroup ℤ) (charge : Unit → L) :
    burgersNetworkCut L ({false, true} : Finset Bool) ({()} : Finset Unit)
      (fun _ => false) (fun _ => true) charge = 0 := by
  simp [burgersNetworkCut]
