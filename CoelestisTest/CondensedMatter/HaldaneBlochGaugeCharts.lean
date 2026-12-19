import Coelestis.CondensedMatter.HaldaneBlochGaugeCharts

open Matrix Coelestis.CondensedMatter
open scoped Matrix

example : haldanePauliMatrix 1 0 0 *ᵥ haldaneNorthChart 1 0 0 1 =
    haldaneNorthChart 1 0 0 1 := by
  simpa using (haldane_chart_eigenvectors 1 0 0 1 (by norm_num)).1
