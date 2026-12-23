import FQChem.Multiscale.ChoosingLayers.QuantumEnvironments
import Mathlib.Tactic

/-!
# EM-14 · Directional stationarity in frozen-density embedding

For a fixed environment, consider a differentiable real energy along an admissible
active-density variation. The nonadditive term uses the upstream definition.
At a local minimum of total energy plus the external contribution, the active
and nonadditive derivatives balance the external derivative. This scalar
calculation assumes differentiability and admissibility of the variation. It
does not construct a functional derivative or prove subsystem KS equations.
-/
namespace Coelestis.Embedding
open FQChem.Multiscale

/-- Along a stationary admissible variation, the active and nonadditive slopes
balance the external slope for a fixed environment. -/
theorem frozen_directional_stationarity (total active external : ℝ → ℝ)
    (frozen t vt va ve : ℝ) (ht : HasDerivAt total vt t)
    (ha : HasDerivAt active va t) (he : HasDerivAt external ve t)
    (hmin : IsLocalMin (fun s => total s + external s) t) :
    va + (vt - va) + ve = 0 := by
  -- Fermat's rule for the local minimum of `total + external` at `t`.
  have hcrit : deriv (fun s => total s + external s) t = 0 := hmin.deriv_eq_zero
  have hsum : HasDerivAt (fun s => total s + external s) (vt + ve) t := ht.add he
  rw [hsum.deriv] at hcrit
  -- The active slope cancels; what remains is the total plus external slope.
  linarith

end Coelestis.Embedding
