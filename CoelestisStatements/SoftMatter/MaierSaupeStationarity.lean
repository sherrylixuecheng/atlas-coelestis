import Mathlib

/-!
# Maier–Saupe stationarity on a finite angular quadrature (PS-27)

Use supplied P₂ orientation values p on a finite nonempty quadrature with
positive weights w. For dimensionless coupling a>0 and trial order parameter
s, the partition function is Z(s)=∑ w exp(a s p). The dimensionless free
energy is a s²/2−log Z. Its stationarity is equivalent to the Boltzmann-weighted
mean of p equalling s. The continuum angular integral and the first-order
coexistence transition are outside this result.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.SoftMatter

/-- The orientational partition function in the Maier–Saupe quadrature. -/
noncomputable def maierSaupePartition {ι : Type*} [Fintype ι]
    (w p : ι → ℝ) (a s : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (a * s * p i)

/-- The predicted order parameter in the supplied orientational field. -/
noncomputable def maierSaupeMean {ι : Type*} [Fintype ι]
    (w p : ι → ℝ) (a s : ℝ) : ℝ :=
  (∑ i, p i * (w i * Real.exp (a * s * p i))) / maierSaupePartition w p a s

/-- The dimensionless Maier–Saupe quadrature potential. -/
noncomputable def maierSaupeEnergy {ι : Type*} [Fintype ι]
    (w p : ι → ℝ) (a s : ℝ) : ℝ :=
  a * s ^ 2 / 2 - Real.log (maierSaupePartition w p a s)

/-- Stationarity of the quadrature potential is exactly self-consistency. -/
theorem maierSaupe_stationary_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (w p : ι → ℝ) (a s : ℝ) (hw : ∀ i, 0 < w i) (ha : 0 < a) :
    deriv (maierSaupeEnergy w p a) s = 0 ↔ s = maierSaupeMean w p a s := by
  sorry

end Coelestis.SoftMatter
