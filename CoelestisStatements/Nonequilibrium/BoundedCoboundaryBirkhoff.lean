import Mathlib.Dynamics.BirkhoffSum.NormedSpace

/-!
# NE-17 · Pointwise Birkhoff limits of an invariant part plus a bounded coboundary

For a self-map, an invariant real observable and a perturbation bounded along the
specified forward orbit, the average of the invariant observable plus the perturbation's
coboundary converges to the invariant value at the starting point. The bounded endpoint
difference divided by sample size vanishes. Almost-everywhere convergence for general
integrable observables and the conditional expectation remain open.
-/

open Filter
open scoped Topology

namespace Coelestis.Nonequilibrium
set_option autoImplicit false

theorem birkhoffAverage_invariant_add_bounded_coboundary {α : Type*} (f : α → α)
    (g u : α → ℝ) (x : α) (hg : ∀ y, g (f y) = g y)
    (hu : Bornology.IsBounded (Set.range (fun n : ℕ => u (f^[n] x)))) :
    Tendsto (fun n => birkhoffAverage ℝ f (fun y => g y + (u (f y) - u y)) n x)
      atTop (𝓝 (g x)) := by
  sorry

end Coelestis.Nonequilibrium
