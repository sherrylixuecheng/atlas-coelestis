import Coelestis.SolidState.PattersonFunction

/-!
# Tests for the SS-13 extension · Patterson function

1. **The hypotheses can hold together** (non-vacuity): the headline theorems carry no physical
   hypotheses beyond `n ≠ 0` and a finite set of scatterers; a real density on `ZMod 3` and the
   two-atom bcc basis instantiate them.
2. **Known answers**: the Patterson function of a constant unit density on `ZMod n` is `n` at
   every shift; a single scatterer with `f = 2` at the origin has `F = 2` and `|F|² = 4`; for
   the bcc basis at `(110)` the Patterson sum over the four interatomic vectors equals
   `|F|² = 2² = 4`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState Complex Real

/-- Known answer: a constant unit density has `P(u) = n` for every shift `u`. -/
example (n : ℕ) [NeZero n] (u : ZMod n) : patterson (fun _ : ZMod n => (1 : ℂ)) u = n := by
  simp [patterson, ZMod.card]

/-- Non-vacuity: centrosymmetry for a real density on `ZMod 3`. -/
example : patterson (fun j : ZMod 3 => ((j.val : ℝ) : ℂ)) (-1) =
    patterson (fun j : ZMod 3 => ((j.val : ℝ) : ℂ)) 1 :=
  patterson_neg_of_real (fun j : ZMod 3 => (j.val : ℝ)) 1

/-- Known answer: one scatterer with `f = 2` at the origin has `F = 2` for every reflection. -/
example (h k l : ℤ) :
    weightedStructureFactor (fun _ : Fin 1 => (2 : ℝ)) (fun _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      h k l = 2 := by
  simp [weightedStructureFactor]

/-- Friedel's law for the weighted one-scatterer cell. -/
example :
    Complex.normSq (weightedStructureFactor (fun _ : Fin 1 => (2 : ℝ))
      (fun _ => ((1/4 : ℝ), (0 : ℝ), (0 : ℝ))) (-1) 0 0) =
    Complex.normSq (weightedStructureFactor (fun _ : Fin 1 => (2 : ℝ))
      (fun _ => ((1/4 : ℝ), (0 : ℝ), (0 : ℝ))) 1 0 0) := by
  simpa only [neg_zero] using normSq_weightedStructureFactor_neg (fun _ : Fin 1 => (2 : ℝ))
    (fun _ => ((1/4 : ℝ), (0 : ℝ), (0 : ℝ))) 1 0 0

/-- Known answer: for bcc `(110)` the Patterson sum over interatomic vectors is `|F|² = 4`. -/
example :
    ∑ i, ∑ j, Complex.exp (2 * π * I * (((1 : ℤ) : ℂ) * (((bccBasis i).1 - (bccBasis j).1 : ℝ) : ℂ)
      + ((1 : ℤ) : ℂ) * (((bccBasis i).2.1 - (bccBasis j).2.1 : ℝ) : ℂ)
      + ((0 : ℤ) : ℂ) * (((bccBasis i).2.2 - (bccBasis j).2.2 : ℝ) : ℂ))) = 4 := by
  have hP := normSq_structureFactor_eq_sum_diff bccBasis 1 1 0
  rw [bcc_structureFactor_of_even 1 1 0 (by decide)] at hP
  exact hP.symm.trans (by norm_num [Complex.normSq_ofNat])

/-- Friedel's law for the bcc basis: `|F(1̄00)|² = |F(100)|²`. -/
example : Complex.normSq (structureFactor bccBasis (-1) 0 0) =
    Complex.normSq (structureFactor bccBasis 1 0 0) := by
  simpa only [neg_zero] using normSq_structureFactor_neg bccBasis 1 0 0

end Coelestis.SolidState.Test
