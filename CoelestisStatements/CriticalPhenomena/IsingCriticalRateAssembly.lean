import CoelestisStatements.CriticalPhenomena.IsingEvenRate
import CoelestisStatements.CriticalPhenomena.KramersWannierGridDuality

/-!
# CP-05 and CP-04 · Even-sector trace estimates and the Ising critical point

The isotropic zero-field model has nearest-neighbour coupling K on the square
lattice. The pressure is the logarithm of the partition sum per site. An
estimate on the projected trace at a single square height, for arbitrarily
large even circumferences, suffices to identify its bulk limit. The estimate
can be obtained from the even sign sum of Kastening (2002), equations (37),
(46) and (48). The finite spectral identity is an explicit hypothesis.

The two seam comparisons and midpoint quadrature identify the joint torus
limit with the free-grid pressure and then with the Onsager integral.
The existing integral singularity theorem locates the failure of C².
This argument does not diagonalize the physical transfer matrix.
-/

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- The boundary seams do not change the joint pressure limit. -/
theorem ising_joint_pressure_tendsto_sqGrid (K : ℝ)
    (width height : ℕ → ℕ) (hw : Tendsto width atTop atTop) (hh : Tendsto height atTop atTop) :
    Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop (𝓝 (sqGridFreeEnergy K)) := by
  sorry

/-- The even trace at square height has the same limiting pressure as the spin sum. -/
theorem ising_even_square_pressure_tendsto (K : ℝ) :
    Tendsto (fun w : ℕ => Real.log (isingEvenTrace w K (w + 1)) / ((w : ℝ) + 1) ^ 2)
      atTop (𝓝 (sqGridFreeEnergy K)) := by
  sorry

/-- A linear error in the log trace on a cofinal set of even sizes suffices. -/
theorem sqGridFreeEnergy_of_even_trace_bound (K : ℝ) (hK : 0 < K)
    (hbound : ∃ C : ℝ, ∃ᶠ w in atTop, Even (w + 1) ∧
      |Real.log (isingEvenTrace w K (w + 1)) - ((w : ℝ) + 1) * isingEvenLogRate w K| ≤
        C * ((w : ℝ) + 1)) :
    sqGridFreeEnergy K = Real.log (2 * Real.sinh (2 * K)) / 2 +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t) := by
  sorry

/-- The sign sum gives a linear log error by counting sign choices. -/
theorem ising_even_square_trace_bound_of_sign_sum (K : ℝ) (hK : 0 < K)
    (hspec : ∃ᶠ w in atTop, Even (w + 1) ∧
      isingEvenTrace w K (w + 1) = isingEvenSignSum w K (w + 1)) :
    ∃ C : ℝ, ∃ᶠ w in atTop, Even (w + 1) ∧
      |Real.log (isingEvenTrace w K (w + 1)) - ((w : ℝ) + 1) * isingEvenLogRate w K| ≤
        C * ((w : ℝ) + 1) := by
  sorry

/-- The periodic pressure converges to the Onsager integral for every diverging aspect sequence. -/
theorem ising_joint_onsager_of_even_sign_sum (K : ℝ) (hK : 0 < K)
    (hspec : ∃ᶠ w in atTop, Even (w + 1) ∧
      isingEvenTrace w K (w + 1) = isingEvenSignSum w K (w + 1))
    (width height : ℕ → ℕ) (hw : Tendsto width atTop atTop) (hh : Tendsto height atTop atTop) :
    Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  sorry

/-- The unique positive failure of twice continuous differentiability follows from the trace estimate. -/
theorem sqGridFreeEnergy_critical_of_even_trace_bound
    (hbound : ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∃ᶠ w in atTop, Even (w + 1) ∧
      |Real.log (isingEvenTrace w K (w + 1)) - ((w : ℝ) + 1) * isingEvenLogRate w K| ≤
        C * ((w : ℝ) + 1))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  sorry

/-- Only the even sign sum on a cofinal set of squares is required at each coupling. -/
theorem sqGridFreeEnergy_critical_of_even_sign_sum
    (hspec : ∀ K : ℝ, 0 < K → ∃ᶠ w in atTop, Even (w + 1) ∧
      isingEvenTrace w K (w + 1) = isingEvenSignSum w K (w + 1))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  sorry

end Coelestis.CriticalPhenomena
