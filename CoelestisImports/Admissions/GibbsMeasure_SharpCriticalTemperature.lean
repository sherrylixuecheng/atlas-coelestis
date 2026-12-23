import GibbsMeasure.Model.SharpCriticalTemperature

/-!
# GibbsMeasure sharp critical inverse-temperature threshold for the 2D Ising model

This admission exposes the pinned GibbsMeasure theorem defining the critical inverse
temperature as the infimum of the non-uniqueness set.  It records only the exact
threshold dichotomy and the proved bracket `1/4 ≤ βc ≤ log 3`; it does not identify
the numerical value of `βc` or assert the Onsager/Yang solution.

No catalogue entry currently admits this module; it is kept as standalone infrastructure.
Neither CP-03 (low-temperature phase coexistence) nor CP-04 (Kramers–Wannier self-dual
point) relies on it.
-/
