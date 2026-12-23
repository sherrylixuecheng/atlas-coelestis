import CRNT.Theorems.DeficiencyZero.BirchExistence

/-!
# crnt-lean Birch existence foundation

This admission exposes the vendored crnt-lean analytic Birch existence results.
It records the upstream scope without adding a new local proof. Shared infrastructure, not
the admission of a catalogue entry: KN-04 relies on `CRNT.birch_existence` through
`CRNT.Equilibria.DetailedBalanceToric`, and KN-21 through `CRNT.Kinetics.Generalized`.
-/
