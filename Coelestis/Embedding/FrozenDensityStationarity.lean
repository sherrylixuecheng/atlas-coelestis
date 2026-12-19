import FQChem.Multiscale.ChoosingLayers.QuantumEnvironments
import Mathlib.Tactic

/-!
# EM-08 · Directional stationarity in frozen-density embedding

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
  have hna : HasDerivAt (nonadditive total active frozen) (vt - va) t :=
    (ht.sub ha).sub_const frozen
  have hz : vt + ve = 0 := hmin.hasDerivAt_eq_zero (ht.add he)
  have hs : HasDerivAt (fun s => active s + nonadditive total active frozen s + frozen + external s)
      (va + (vt - va) + ve) t := ((ha.add hna).add_const frozen).add he
  have heq : (fun s => active s + nonadditive total active frozen s + frozen + external s) =
      (fun s => total s + external s) := by
    funext s
    unfold nonadditive
    ring
  rw [heq] at hs
  exact hmin.hasDerivAt_eq_zero hs

end Coelestis.Embedding
