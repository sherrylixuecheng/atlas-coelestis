import Coelestis.Embedding.DMFTHypercubicShellCount

/-!
# Tests for EM-11 · Shell count on the hypercubic lattice

* Known answers: the square lattice `ℤ²` has 4 nearest neighbours and 8 sites at ℓ¹ distance 2
  (bounds `(2·2)^1 = 4` and `(2·2)^2 = 16`); the cubic lattice `ℤ³` has 6 nearest neighbours.
* Witness: every propagator equal to its bound `1/(√(d+1))^r` satisfies `hLines` with `C = 1`
  in every dimension; the theorem then gives the shell bound and the limit for these nonzero
  propagators.
-/

set_option autoImplicit false

namespace Coelestis.Embedding.DMFTHypercubicShellCountTest

open Filter Coelestis.Embedding
open scoped Topology

example : (hypercubicShell 2 1).card = 4 := by decide

example : (hypercubicShell 2 2).card = 8 := by decide

example : (hypercubicShell 3 1).card = 6 := by decide

example : (hypercubicShell 2 2).card ≤ (2 * 2) ^ 2 := hypercubicShell_card_le 2 2

/-- The saturating propagator `1/(√(d+1))^r`. -/
noncomputable def saturating (r : ℕ) (d : ℕ) (_j : Fin (d + 1) → ℤ) : ℂ :=
  ((1 / (Real.sqrt ((d : ℝ) + 1)) ^ r : ℝ) : ℂ)

theorem saturating_lines (r d : ℕ) (j : Fin (d + 1) → ℤ) :
    ‖saturating r d j‖ ≤ 1 / (Real.sqrt ((d : ℝ) + 1)) ^ r := by
  rw [saturating, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

example (U : ℝ) : Tendsto (fun d : ℕ =>
      ∑ j ∈ hypercubicShell (d + 1) 2,
        ‖hubbardSecondOrderTerm U (saturating 2 d j) (saturating 2 d j) (saturating 2 d j)‖)
      atTop (𝓝 0) :=
  hubbardSecondOrder_hypercubic_shell_tendsto_zero 2 (by norm_num) U 1
    (saturating 2) (saturating 2) (saturating 2) zero_le_one
    (fun d j _ => ⟨saturating_lines 2 d j, saturating_lines 2 d j, saturating_lines 2 d j⟩)

example (U : ℝ) (d : ℕ) :
    ∑ j ∈ hypercubicShell (d + 1) 1,
        ‖hubbardSecondOrderTerm U (saturating 1 d j) (saturating 1 d j) (saturating 1 d j)‖
      ≤ ‖U‖ ^ 2 * 2 ^ 1 * 1 ^ 3 / (Real.sqrt ((d : ℝ) + 1)) ^ 1 :=
  hubbardSecondOrder_hypercubic_shell_bound d 1 U 1 (saturating 1 d) (saturating 1 d)
    (saturating 1 d) zero_le_one
    (fun j _ => ⟨saturating_lines 1 d j, saturating_lines 1 d j, saturating_lines 1 d j⟩)

end Coelestis.Embedding.DMFTHypercubicShellCountTest
