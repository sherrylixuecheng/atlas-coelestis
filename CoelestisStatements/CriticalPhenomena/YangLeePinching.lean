import CoelestisStatements.CriticalPhenomena.YangLeeZeros

/-!
# CP-07 · Yang–Lee zero accumulation at a nonanalytic pressure point

Use centered fugacity coordinates and finite-volume partition polynomials
normalized at the center, with roots listed with multiplicity. The normalized
degree is eventually bounded. If a disk is eventually free of roots, compactness
of the countable product of coefficient disks gives a convergent subsequence of
the pressure coefficients. Its analytic limit agrees with the assumed pointwise
real thermodynamic pressure by uniqueness of limits. Rescaling arbitrarily small
disks then shows that nonanalyticity forces actual partition zeros arbitrarily
near the center at arbitrarily large volumes.

The real thermodynamic limit is a hypothesis. The statements give a necessary
condition for its nonanalyticity and do not establish a model-specific zero locus.
-/

namespace Coelestis.CriticalPhenomena

open Filter Metric Set
open scoped Topology

/-- Eventual zero exclusion yields a holomorphic extension of the pointwise real
pressure limit in the chosen disk. Compactness supplies the coefficient subsequence
from the normalized degree bound. -/
theorem yangLee_analyticExtension_of_zeroFree {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hroots : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖roots n j‖)
    {p : ℝ → ℝ}
    (hlimit : ∀ x ∈ ball (0 : ℝ) 1,
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x))) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℝ) 1, (P (x : ℂ)).re = p x := by
  sorry

/-- A nonanalytic real thermodynamic pressure at the chosen center forces an
actual partition zero inside every disk about that center at arbitrarily large
volumes. Nonzero listed roots express the normalization at the center. -/
theorem yangLee_zeros_accumulate_of_not_analytic {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hcenter : ∀ᶠ n in atTop, ∀ j, roots n j ≠ 0)
    {p : ℝ → ℝ}
    (hlimit : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ),
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x)))
    (hsing : ¬ AnalyticAt ℝ p 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < ε ∧ yangLeePartition (roots n) (roots n j) = 0 := by
  sorry

end Coelestis.CriticalPhenomena
