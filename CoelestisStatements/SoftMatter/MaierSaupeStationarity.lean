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
  have hZpos : 0 < maierSaupePartition w p a s :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty
  have hZ : HasDerivAt (maierSaupePartition w p a)
      (a * ∑ i, p i * (w i * Real.exp (a * s * p i))) s := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    have hArg : HasDerivAt (fun t : ℝ => a * t * p i) (a * p i) s := by
      simpa using (((hasDerivAt_id s).const_mul a).mul_const (p i))
    exact (hArg.exp.const_mul (w i)).congr_deriv (by ring)
  have hQuadratic : HasDerivAt (fun t : ℝ => a * t ^ 2 / 2) (a * s) s := by
    exact ((((hasDerivAt_id' s).pow 2).const_mul a).div_const 2).congr_deriv (by ring)
  have hEnergy : HasDerivAt (maierSaupeEnergy w p a)
      (a * (s - maierSaupeMean w p a s)) s := by
    exact (hQuadratic.sub (hZ.log hZpos.ne')).congr_deriv (by
      unfold maierSaupeMean
      ring)
  rw [hEnergy.deriv, mul_eq_zero, or_iff_right ha.ne', sub_eq_zero]

end Coelestis.SoftMatter
