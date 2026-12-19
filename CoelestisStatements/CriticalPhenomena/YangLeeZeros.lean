import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# CP-07 · Yang–Lee analyticity in a zero-free disk

Translate and rescale fugacity so that the point of interest is zero and the disk
being tested is the unit disk. Finite-volume data are roots listed with multiplicity.
The partition polynomial is normalized by its nonzero value at the center.
Its reduced pressure difference is the real part of a sum of local logarithms,
weighted by inverse volume. The hypothesis of bounded degree per volume and an
eventual zero-free disk give a uniform bound on the coefficients of these logarithms.
If the normalized inverse-root moments converge coefficientwise, dominated
convergence then gives the pressure limit, and the bound gives its analytic extension.

The convergence of inverse-root moments is explicit. The result does not prove
that premise from general thermodynamic hypotheses, or a model-specific zero locus.
The root lists must be nonzero for their entries to represent zeros of the
center-normalized polynomial.
-/

namespace Coelestis.CriticalPhenomena

open Filter Metric Set
open scoped BigOperators Topology

/-- Partition polynomial divided by its value at the chosen center. Each root is
given in coordinates relative to that center and in units of the disk radius. -/
noncomputable def yangLeePartition {d : ℕ} (roots : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∏ j, (1 - z / roots j)

/-- Taylor coefficients of the normalized logarithm. The zero-degree term is zero
because the polynomial is normalized at the center. -/
noncomputable def yangLeeCoeff {d : ℕ} (roots : Fin d → ℂ) (w : ℝ) (k : ℕ) : ℂ :=
  -(w : ℂ) * ∑ j, (roots j)⁻¹ ^ k / (k : ℂ)

/-- The pressure power series in a zero-free disk recovers the real logarithm of
the modulus of the center-normalized finite-volume partition polynomial. -/
theorem yangLee_pressureSeries {d : ℕ} (roots : Fin d → ℂ) (w : ℝ)
    (hroots : ∀ j, 1 ≤ ‖roots j‖) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, yangLeeCoeff roots w k * z ^ k).re =
      w * Real.log ‖yangLeePartition roots z‖ := by
  sorry

/-- A uniform bound on the number of roots per volume bounds each Taylor
coefficient on the rescaled zero-free disk. -/
theorem yangLee_coeff_norm_le {d : ℕ} (roots : Fin d → ℂ) {w : ℝ} (hw : 0 ≤ w)
    (hroots : ∀ j, 1 ≤ ‖roots j‖) (k : ℕ) :
    ‖yangLeeCoeff roots w k‖ ≤ w * d := by
  sorry

/-- Under coefficientwise convergence of the normalized inverse-root moments,
the eventual zero-free disk yields analytic limiting pressure there. The real
part of the analytic function is the limit of the finite-volume pressure
differences at every point of the disk. -/
theorem yangLee_analyticPressure {d : ℕ → ℕ} (roots : ∀ n, Fin (d n) → ℂ)
    (w : ℕ → ℝ) (c : ℕ → ℂ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hroots : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖roots n j‖)
    (hmoments : ∀ k, Tendsto (fun n => yangLeeCoeff (roots n) (w n) k) atTop (𝓝 (c k))) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) z‖)
          atTop (𝓝 (P z).re) := by
  sorry

/-- A nonanalytic real pressure limit forces roots into the test disk at
arbitrarily large volumes, under the degree and inverse-root moment hypotheses.
The root lists are eventually nonzero, and the conclusion identifies actual
zeros of the normalized polynomial. The radius is arbitrary through the choice
of fugacity units. -/
theorem yangLee_frequentRoots_of_not_analytic {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) (c : ℕ → ℂ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hcenter : ∀ᶠ n in atTop, ∀ j, roots n j ≠ 0)
    (hmoments : ∀ k, Tendsto (fun n => yangLeeCoeff (roots n) (w n) k) atTop (𝓝 (c k)))
    {p : ℝ → ℝ}
    (hlimit : ∀ x ∈ ball (0 : ℝ) 1,
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x)))
    (hsing : ¬ AnalyticAt ℝ p 0) :
    ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < 1 ∧ yangLeePartition (roots n) (roots n j) = 0 := by
  sorry

end Coelestis.CriticalPhenomena
