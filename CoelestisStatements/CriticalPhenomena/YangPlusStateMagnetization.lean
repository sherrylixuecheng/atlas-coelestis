import CoelestisStatements.CriticalPhenomena.YangMagnetizationConcavity
import CoelestisStatements.CriticalPhenomena.IsingPlusDiagonalClustering
import CoelestisStatements.CriticalPhenomena.PlusPhaseGKS

/-!
# CP-36 · Yang's magnetization from the diagonal limit of the Ising plus state

The state is the zero-field ferromagnetic all-plus boundary limit on the square
lattice, with nonnegative coupling and inverse temperature in the ordered regime. The
actual diagonal spin correlations cluster to the squared signed spin mean. This mean is
the one-site magnetization and is nonnegative by the first Griffiths inequality.
Thus the Szegő limit for these correlations implies Yang's magnetization formula.
Identifying the diagonal expectation with a Toeplitz determinant and proving its limit
for the physical symbol remain separate steps.
-/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.GibbsMeasure
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- The physical diagonal correlation limit of the zero-field Ising plus state
implies the ordered-phase magnetization formula. -/
theorem yang_plusState_magnetization_of_diagonal_szego_limit
    (β J : ℝ) (hβ : 0 ≤ β) (hJ : 0 ≤ J) (hOrdered : 1 < Real.sinh (2 * β * J))
    (hSzego : Tendsto (fun n : ℕ =>
      ∫ σ : (Fin 2 → ℤ) → Bool, spin (σ 0) * spin (σ (fun _ : Fin 2 => (n : ℤ)))
        ∂(plusState (latticeGraph 2) J 0 β : Measure ((Fin 2 → ℤ) → Bool))) atTop
      (𝓝 (Real.exp (∑' j, isingDiagonalSzegoTerm ((Real.sinh (2 * β * J))⁻¹ ^ 2) j)))) :
    plusMag (latticeGraph 2) J 0 β 0 = (1 - (Real.sinh (2 * β * J))⁻¹ ^ 4) ^ (1 / 8 : ℝ) := by
  sorry

end Coelestis.CriticalPhenomena
