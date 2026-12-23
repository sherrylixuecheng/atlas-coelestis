import CoelestisStatements.Nonequilibrium.BiasedWalkUncertainty
import Mathlib.Analysis.Real.Sqrt

/-!
# NE-56 · Thermodynamic uncertainty for parallel biased walk channels (part of NE-38)

For positive forward and backward rates, use the supplied additive mean, variance and
entropy production of independent homogeneous biased currents over positive time.
The single-channel bound and weighted Cauchy–Schwarz give the uncertainty relation
for real current weights. Interacting networks and moment derivations remain open.
-/

open scoped BigOperators

namespace Coelestis.Nonequilibrium
set_option autoImplicit false

theorem parallelWalkUncertainty {ι : Type*} [Fintype ι]
    (a b w : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {T : ℝ} (hT : 0 < T) :
    2 * (T * ∑ i, w i * (a i - b i))^2 ≤
      (T * ∑ i, w i ^ 2 * (a i + b i)) *
        (T * ∑ i, (a i - b i) * Real.log (a i / b i)) := by
  sorry

end Coelestis.Nonequilibrium
