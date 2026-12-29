import CoelestisStatements.QuantumFieldTheory.GoldstoneBoundaryAtomAssembly
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# QF-11 · Weak subsequential Goldstone energy spectra under a field moment bound

The finite-volume spectral measures are weighted by squared field overlaps.
An eventual bound on their first energy moment gives a uniform upper-energy
tail bound. Together with an eventual bound on their total weights, this
gives a common subsequence whose original spectra converge against every
bounded continuous energy test. The local boundary budget, persistent
charge-field pairing and bounded charge strength then give the lower bound
on the zero-energy atom in this measure.

This is an energy measure. Its identification with a joint relativistic
energy–momentum spectrum and a massless one-particle pole remains open.
For the relativistic problem, see Goldstone, Salam and Weinberg,
Phys. Rev. 127, 965–970 (1962), §III, DOI 10.1103/PhysRev.127.965.
The compactness step uses Mathlib's finite-measure Prokhorov theorem.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ComplexConjugate NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A common weakly convergent subsequence of the original spectral measures
exists when the field strength and first field energy moment are bounded. -/
theorem goldstone_tight_field_spectrum_subsequence {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ≥0) (a : ∀ n, ι n → ℂ) {M C : ℝ}
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (E n i : ℝ) * ‖a n i‖ ^ 2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure ℝ≥0), StrictMono φ ∧
      ∀ f : BoundedContinuousFunction ℝ≥0 ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 * f (E (φ n) i))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ≥0))) := by
  sorry

/-- With a bounded first field energy moment, the boundary budget forces
a zero-energy atom in a weak subsequential limit of the original spectra. -/
theorem goldstone_tight_atom_of_boundary_budget
    {ι X : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, DecidableEq (X n)]
    (E : ∀ n, ι n → ℝ≥0) (o : ∀ n, ι n) (Q : ∀ n, Matrix (ι n) (ι n) ℂ)
    (a : ∀ n, ι n → ℂ) (sites boundary : ∀ n, Finset (X n))
    (H : ∀ n, X n → Matrix (ι n) (ι n) ℂ) (budget : ℕ → ℝ) {b K M C : ℝ}
    (hb : 0 < b) (hK : 0 < K)
    (hGround : ∀ n, E n (o n) = 0) (hExcited : ∀ n i, i ≠ o n → 0 < E n i)
    (hHerm : ∀ n i, Q n (o n) i = conj (Q n i (o n)))
    (hChargeCenter : ∀ n, Q n (o n) (o n) = 0) (hFieldCenter : ∀ n, a n (o n) = 0)
    (hHamiltonian : ∀ n, (∑ x ∈ sites n, H n x) =
      Matrix.diagonal (fun i => ((E n i : ℝ) : ℂ)))
    (hInterior : ∀ n x, x ∈ sites n → x ∉ boundary n → H n x * Q n = Q n * H n x)
    (hLocalBound : ∀ n x, x ∈ sites n → x ∈ boundary n →
      (goldstoneDoubleComm (Q n) (H n x) (o n) (o n)).re ≤ budget n)
    (hBoundary : Tendsto (fun n => (((sites n).filter (· ∈ boundary n)).card : ℝ) * budget n)
      atTop (𝓝 0))
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, Q n i (o n) * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖Q n i (o n)‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (E n i : ℝ) * ‖a n i‖ ^ 2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure ℝ≥0), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction ℝ≥0 ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 * f (E (φ n) i))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ≥0)))) ∧
      b ^ 2 / K ≤ (μ : Measure ℝ≥0).real {0} := by
  sorry

end Coelestis.QuantumFieldTheory
