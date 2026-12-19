import LandauDamping.Book.Independent.Core

/-!
# The finite source-datum carrier

This module packages exactly the physical and retained coefficient data occurring in the initial
datum clause of `thm:MV`.  In particular, synthesis and Gevrey finiteness stop at the explicit
integer moment order `m`; the structure does not manufacture an all-order coefficient family.
-/

namespace LandauDamping

namespace IndepMV

open MeasureTheory
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-- Measurability and finiteness of one mixed coefficient at the source Gevrey weight. -/
def FiniteGevreyCoeff (lam s : ℝ)
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  AEStronglyMeasurable (Function.uncurry a) (Measure.count.prod volume) ∧
    (∫⁻ p, ENNReal.ofReal
      ((gevWeight lam s p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      ∂(Measure.count.prod volume)) ≠ ⊤

/-- Retained velocity moments of `u`, pinned by the independent mixed synthesis identity. -/
def IsMomentSynthesisOn (N : ℕ)
    (a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ alpha ∈ multiIdx d N,
    IsMixedSynthesis (a alpha)
      (fun x v => ((velMonomial alpha v : ℝ) : ℂ) * u x v)

/-- The source datum of `thm:MV`, with coefficient assumptions only through `|alpha| ≤ m`. -/
structure SourceDatum (m : ℕ) (lam s : ℝ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry u)
  periodic : Periodic2Pi u
  synthesis : IsMomentSynthesisOn m a u
  finite : ∀ alpha ∈ multiIdx d m, FiniteGevreyCoeff lam s (a alpha)
  real : ∀ x v, star (u x v) = u x v

/-- The finite source norm, written using the same `ENNReal` integral as
`FiniteGevreyCoeff` and converted to a real only after finiteness has been recorded. -/
def sourceDatumSize {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (_D : SourceDatum m lam s u a) : ℝ :=
  ∑ alpha ∈ multiIdx d m, Real.sqrt
    ((∫⁻ p, ENNReal.ofReal
      ((gevWeight lam s p.1 p.2 * ‖a alpha p.1 p.2‖) ^ 2)
      ∂(Measure.count.prod volume)).toReal)

theorem sourceDatumSize_nonneg {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : SourceDatum m lam s u a) : 0 ≤ sourceDatumSize D := by
  exact Finset.sum_nonneg fun alpha _ => Real.sqrt_nonneg _

end

end IndepMV

end LandauDamping
