import Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis

/-! QA-19 · Unfolding a zero profile contributes zero on all translated
cells. With two flux residues the first excited states in distinct
residues have zero inner product and a first excited state has norm one. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace Coelestis.AdvancedQuantum
open QuantumMechanics.OneDimension

example :
    (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) 1,
      (‖(fun (_ : ℤ) (_ : ℝ) => (0 : ℂ)) (0 - n * 2) x‖ₑ)^2) = 0 := by
  simpa using landau_torus_matched_residue_norm 2 1 zero_lt_one
    (fun _ _ => (0 : ℂ)) (by intros; rfl) 0

example (Q : HarmonicOscillator) :
    ⟪landauUnfoldedMode 2 Q (0, 1), landauUnfoldedMode 2 Q (1, 1)⟫_ℂ = 0 := by
  have h : ((0, 1) : Fin 2 × ℕ) ≠ (1, 1) := by decide
  simpa [h] using
    orthonormal_iff_ite.mp (landau_unfolded_modes_orthonormal 2 Q) (0, 1) (1, 1)

example (Q : HarmonicOscillator) : ‖landauUnfoldedMode 2 Q (0, 1)‖ = 1 :=
  (landau_unfolded_modes_orthonormal 2 Q).1 (0, 1)

end Coelestis.AdvancedQuantum

open Coelestis.AdvancedQuantum

-- Nonzero matched Gaussian family f j x = exp(-(x - j)²) with N = 3 residues, cell length 3:
-- the unfolded cell norms add up to the full-line norm of the j = 1 profile.
example :
    (∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) 3,
      (‖(fun (j : ℤ) (x : ℝ) => (Real.exp (-(x - j) ^ 2) : ℂ)) (1 - n * 3) x‖ₑ)^2) =
      ∫⁻ x, (‖(Real.exp (-(x - 1) ^ 2) : ℂ)‖ₑ)^2 := by
  have h := landau_torus_matched_residue_norm 3 3 (by norm_num)
    (fun (j : ℤ) (x : ℝ) => (Real.exp (-(x - j) ^ 2) : ℂ))
    (by intro j x; push_cast; ring_nf) 1
  simpa using h
