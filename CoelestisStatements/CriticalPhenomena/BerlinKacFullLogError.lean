import CoelestisStatements.CriticalPhenomena.BerlinKacZeroMode

/-!
# CP-19 · Finite-volume suppression of the spherical model's zero-mode logarithm

The condensed saddle provides an upper bound on its mass, while positivity
of the excited resolvent gives a lower bound. Thus the zero-mode logarithm
and the change in the excited log determinant together have a controlled
normalized error. Convergence of the excited-mode logarithmic Riemann
sum and identification with the partition free energy remain separate.

## CP-19 · Excited-mode logarithmic free-energy error

The excited-mode log-determinant changes by at most the mass times
the zero-mass excited resolvent. In the finite condensed regime
the normalized perturbation is at most (β−δ)/(Vδ), where V is the
number of modes. This treats the positive modes only. Their lattice
Riemann sum, the zero-mode logarithm and the identification of the
saddle action with the spherical free energy need further analysis.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

theorem berlinKac_excited_log_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gap : ι → ℝ) (z : ι) (β m δ : ℝ)
    (hm : 0 < m) (hδ : 0 < δ) (hz : gap z = 0) (hg : ∀ i ≠ z, 0 < gap i)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hdeficit : (∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤
      (Fintype.card ι : ℝ) * (β - δ)) :
    let error := ∑ i ∈ Finset.univ.erase z, (Real.log (m + gap i) - Real.log (gap i))
    0 ≤ error ∧ error ≤ (β - δ) / δ := by
  sorry

/-- Bound the full log determinant relative to the massless excited modes
at a condensed saddle. The bound is of order logarithmic volume over volume. -/
theorem berlinKac_full_log_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gap : ι → ℝ) (z : ι) (β m δ : ℝ)
    (hm : 0 < m) (hδ : 0 < δ) (hz : gap z = 0) (hg : ∀ i ≠ z, 0 < gap i)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hdeficit : (∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤
      (Fintype.card ι : ℝ) * (β - δ))
    (hlarge : 1 ≤ (Fintype.card ι : ℝ) * δ) :
    |((∑ i, Real.log (m + gap i)) -
      ∑ i ∈ Finset.univ.erase z, Real.log (gap i)) / (Fintype.card ι : ℝ)| ≤
    (Real.log ((Fintype.card ι : ℝ) * β) + (β - δ) / δ) / (Fintype.card ι : ℝ) := by
  sorry

end Coelestis.CriticalPhenomena
