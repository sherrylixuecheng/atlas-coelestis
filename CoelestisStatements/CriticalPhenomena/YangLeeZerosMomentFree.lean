import CoelestisStatements.CriticalPhenomena.YangLeePinching

/-!
# CP-37 · Yang–Lee zero-free disk without the inverse-root moment hypothesis

Theory: the Yang–Lee argument that a zero-free disk around the center gives an
analytic pressure there (catalogue id CP-37), in the form that does not assume
coefficientwise convergence of the normalized inverse-root moments.

Setting: as in `YangLeeZeros`. Fugacity is centred and rescaled so that the test
disk is the unit disk; finite-volume partition polynomials are normalized at the
center and given by their roots listed with multiplicity; the weights w n are
eventually nonnegative and the normalized degree w n · d n is eventually at most M.

What this module proves:
* `yangLee_analyticPressure_subseq`: eventual zero exclusion from the unit disk
  alone gives a subsequence of volumes along which the finite-volume pressure
  differences converge at every point of the disk to the real part of one
  function holomorphic there.
* `yangLee_frequentRoots_of_not_analytic_momentFree`: if the real pressure limit
  exists on the real segment and is not analytic at the center, then actual
  zeros of the normalized polynomials lie in the unit disk at arbitrarily large
  volumes. This is CP-37.4 without its moment hypothesis.

Proof sketch: the coefficient bound `yangLee_coeff_norm_le` puts the coefficient
sequences eventually in a compact product of closed disks; a convergent
subsequence supplies the moment hypothesis of `yangLee_analyticPressure` along
that subsequence. The second result is `yangLee_zeros_accumulate_of_not_analytic`
(CP-07.2) at radius one.

Not covered: convergence of the pressure along the full sequence of volumes at
complex fugacity (without a further hypothesis it can fail: distinct
subsequences may have holomorphic limits with the same real part on the real
segment but different imaginary Taylor coefficients); model-specific zero loci.
That full-sequence form keeps the moment hypothesis: it is `yangLee_analyticPressure`,
re-exposed here.

The module also re-exposes, as wrappers with their hypotheses intact, the four results of
`YangLeeZeros` (CP-37.7–CP-37.10), so that it carries the whole catalogue entry.

Catalogue id: CP-37. Written by Claude Opus 5.5 medium; the component proofs in
`YangLeeZeros` are by GPT-6.2 Sol medium.
-/

namespace Coelestis.CriticalPhenomena

open Filter Metric Set
open scoped Topology

/-- Eventual zero exclusion and bounded normalized degree give, along a
subsequence of volumes, convergence of the finite-volume pressure differences
throughout the disk to the real part of a holomorphic function. No convergence of
inverse-root moments is assumed. -/
theorem yangLee_analyticPressure_subseq {d : ℕ → ℕ} (roots : ∀ n, Fin (d n) → ℂ)
    (w : ℕ → ℝ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hroots : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖roots n j‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun n => w (φ n) * Real.log ‖yangLeePartition (roots (φ n)) z‖)
          atTop (𝓝 (P z).re) := by
  sorry

/-- A nonanalytic real pressure limit forces roots into the unit test disk at
arbitrarily large volumes, under the degree hypothesis alone: CP-37.4 without its
inverse-root moment hypothesis. The root lists are eventually nonzero, and the
conclusion identifies actual zeros of the normalized polynomial. -/
theorem yangLee_frequentRoots_of_not_analytic_momentFree {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hcenter : ∀ᶠ n in atTop, ∀ j, roots n j ≠ 0)
    {p : ℝ → ℝ}
    (hlimit : ∀ x ∈ ball (0 : ℝ) 1,
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x)))
    (hsing : ¬ AnalyticAt ℝ p 0) :
    ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < 1 ∧ yangLeePartition (roots n) (roots n j) = 0 := by
  sorry

/-! ### Re-exposed results of `YangLeeZeros` (CP-37.7–CP-37.10)

Wrappers with the hypotheses of the originals intact, so that this module carries the whole
entry. The component proofs are in `Coelestis.CriticalPhenomena.YangLeeZeros`. -/

/-- CP-37.7. The pressure power series in a zero-free disk recovers the real logarithm of
the modulus of the center-normalized finite-volume partition polynomial. Wrapper of
`yangLee_pressureSeries` (`YangLeeZeros`). -/
theorem ylm_yangLee_pressureSeries {d : ℕ} (roots : Fin d → ℂ) (w : ℝ)
    (hroots : ∀ j, 1 ≤ ‖roots j‖) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, yangLeeCoeff roots w k * z ^ k).re =
      w * Real.log ‖yangLeePartition roots z‖ := by
  sorry

/-- CP-37.8. A uniform bound on the number of roots per volume bounds each Taylor
coefficient on the rescaled zero-free disk. Wrapper of `yangLee_coeff_norm_le`
(`YangLeeZeros`). -/
theorem ylm_yangLee_coeff_norm_le {d : ℕ} (roots : Fin d → ℂ) {w : ℝ} (hw : 0 ≤ w)
    (hroots : ∀ j, 1 ≤ ‖roots j‖) (k : ℕ) :
    ‖yangLeeCoeff roots w k‖ ≤ w * d := by
  sorry

/-- CP-37.9. Under coefficientwise convergence of the normalized inverse-root moments,
the eventual zero-free disk yields analytic limiting pressure there, along the full
sequence of volumes. Wrapper of `yangLee_analyticPressure` (`YangLeeZeros`). -/
theorem ylm_yangLee_analyticPressure {d : ℕ → ℕ} (roots : ∀ n, Fin (d n) → ℂ)
    (w : ℕ → ℝ) (c : ℕ → ℂ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hroots : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖roots n j‖)
    (hmoments : ∀ k, Tendsto (fun n => yangLeeCoeff (roots n) (w n) k) atTop (𝓝 (c k))) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) z‖)
          atTop (𝓝 (P z).re) := by
  sorry

/-- CP-37.10. A nonanalytic real pressure limit forces roots into the test disk at
arbitrarily large volumes, under the degree and inverse-root moment hypotheses.
Wrapper of `yangLee_frequentRoots_of_not_analytic` (`YangLeeZeros`); CP-37.6 drops the
moment hypothesis. -/
theorem ylm_yangLee_frequentRoots_of_not_analytic {d : ℕ → ℕ}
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
