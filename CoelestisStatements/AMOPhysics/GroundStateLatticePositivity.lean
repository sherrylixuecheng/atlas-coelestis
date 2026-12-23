import Mathlib

/-!
# AM-27 · Strict positivity of nonnegative finite-lattice stationary states

If a nonnegative stationary amplitude vanishes at a site, the local
Gross–Pitaevskii equation implies vanishing at each adjacent site
because all hopping contributions are nonnegative. Connectivity
propagates vanishing to the entire lattice, contradicting nonzero mass.
This treats the positive-amplitude hypothesis in the finite-lattice
energy excess identity. Stationarity of continuum minimizers and
continuum positivity require different arguments.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

/-- Connectivity promotes a nonnegative nonzero stationary lattice amplitude
to a strictly positive amplitude. -/
theorem discrete_gp_stationary_strict_pos {ι : Type*} [Fintype ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ) (u : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hu : ∀ i, 0 ≤ u i)
    (hmass : ∃ i, 0 < u i)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    ∀ i, 0 < u i := by
  sorry

end Coelestis.AMOPhysics
