import Coelestis.CondensedMatter.HaldaneBlochGaugeCharts

open Matrix Coelestis.CondensedMatter
open scoped Matrix

example : haldanePauliMatrix 1 0 0 *ᵥ haldaneNorthChart 1 0 0 1 =
    haldaneNorthChart 1 0 0 1 := by
  simpa using (haldane_chart_eigenvectors 1 0 0 1 (by norm_num)).1

open Coelestis.CondensedMatter Filter Matrix
open scoped Topology

-- d = (2, 3, 6), r = 7: north chart (13, 2 + 3i) is an eigenvector with eigenvalue 7, and the
-- transition to the south chart holds.
example : haldanePauliMatrix 2 3 6 *ᵥ ![13, 2 + 3 * Complex.I] =
    (7 : ℂ) • ![13, 2 + 3 * Complex.I] := by
  have h := (haldane_chart_eigenvectors 2 3 6 7 (by norm_num)).1
  have hN : haldaneNorthChart 2 3 6 7 = ![13, 2 + 3 * Complex.I] := by
    simp [haldaneNorthChart]; norm_num
  rwa [hN] at h

example : ((2 : ℂ) - 3 * Complex.I) • haldaneNorthChart 2 3 6 7 =
    ((7 : ℂ) + 6) • haldaneSouthChart 2 3 6 7 := by
  simpa using haldane_chart_transition 2 3 6 7 (by norm_num)
