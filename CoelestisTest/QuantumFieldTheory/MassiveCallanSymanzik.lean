import Coelestis.QuantumFieldTheory.MassiveCallanSymanzik

open Coelestis.QuantumFieldTheory


/-- For an exponentially running mass, the mass-transport derivative coefficient
is the mass times its logarithmic rate. -/
example (t κ : ℝ) : HasDerivAt (fun s => Real.exp (κ * s))
    (Real.exp (κ * t) * κ) t := by
  simpa using ((hasDerivAt_id t).const_mul κ).exp
