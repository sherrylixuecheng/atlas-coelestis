import Coelestis.AMOPhysics.RotorSelection

/-!
# Tests for AM-06 · Rotational selection rule `ΔJ = ±1` for a linear rotor

1. **The hypotheses can hold together.** The selection rule applies to the forbidden `ΔJ = 0`
   element `⟨00| cos θ |00⟩`, to a `ΔJ = 2` element and to the `ΔM = 1` element `⟨11| cos θ |00⟩`;
   the factorization AM-06.5 applies to `J = J′ = 0`, `M = M′ = 0`.
2. **The matrix element is not identically zero** (so AM-06.6 is not vacuous):
   `⟨10| cos θ |00⟩ = 1/√3 ≠ 0` from AM-06.7.
3. **Known answers, checked independently of the theorems.** `P_0 = 1` and `P_1(x) = x` from the
   Rodrigues definition, so `∫₋₁¹ P_1 x P_0 dx = ∫₋₁¹ x² dx = 2/3`, the AM-06.2 value at `J = 0`;
   AM-06.2 at `J = 1` gives `4/15`; the downward case `∫₋₁¹ P_J x P_{J+1} dx` has the same value;
   the azimuthal integral is `2π` for `M = M′`.
-/

namespace Coelestis.AMOPhysics.RotorSelectionTest

open Coelestis.AMOPhysics
open Coelestis.AdvancedQuantum (legendreP legendrePoly legendrePoly_eval)
open Polynomial

/-- `ΔJ = 0` is forbidden: `⟨00| cos θ |00⟩ = 0`. -/
example : cosMatrixElement 0 0 0 0 = 0 :=
  rotor_selection_rule 0 0 0 0 (by omega)

/-- `ΔJ = 2` is forbidden: `⟨20| cos θ |00⟩ = 0`. -/
example : cosMatrixElement 2 0 0 0 = 0 :=
  rotor_selection_rule 0 2 0 0 (by omega)

/-- `ΔM = 1` is forbidden for `cos θ` even with `ΔJ = 1`: `⟨11| cos θ |00⟩ = 0`. -/
example : cosMatrixElement 1 1 0 0 = 0 :=
  rotor_selection_rule 0 1 0 1 (by omega)

/-- The factorization hypotheses hold for `J = J′ = 0`, `M = M′ = 0`. -/
example : cosMatrixElement 0 0 0 0 =
    ((ylmNorm 0 0 * ylmNorm 0 0 *
        ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 0 0 x * x * ForMathlib.assocLegendre 0 0 x
      : ℝ) : ℂ) *
      ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((0 - 0 : ℤ) : ℂ) * ϕ) :=
  cosMatrixElement_eq 0 0 0 0 (by simp) (by simp)

/-- The allowed transition `J = 0 → 1`: `⟨10| cos θ |00⟩ = 1/√3`, in particular nonzero. -/
private theorem cosMatrixElement_one_zero : cosMatrixElement 1 0 0 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
  rw [cosMatrixElement_succ_zero 0]
  norm_num

example : cosMatrixElement 1 0 0 0 ≠ 0 := by
  rw [cosMatrixElement_one_zero, Complex.ofReal_ne_zero]
  positivity

/-- `P_0 = 1` from the Rodrigues definition. -/
private theorem legendreP_zero (x : ℝ) : legendreP 0 x = 1 := by
  rw [← legendrePoly_eval]; simp [legendrePoly]

/-- `P_1(x) = x` from the Rodrigues definition. -/
private theorem legendreP_one' (x : ℝ) : legendreP 1 x = x := by
  rw [← legendrePoly_eval]
  simp [legendrePoly]
  ring

/-- Independent check of AM-06.2 at `J = 0`: `∫₋₁¹ P_1 x P_0 = ∫₋₁¹ x² = 2/3`. -/
example : ∫ x in (-1 : ℝ)..1, legendreP 1 x * x * legendreP 0 x = 2 / 3 := by
  simp_rw [legendreP_one', legendreP_zero, mul_one, ← sq]
  rw [integral_pow]
  norm_num

/-- AM-06.2 at `J = 0` agrees with the direct computation. -/
example : ∫ x in (-1 : ℝ)..1, legendreP 1 x * x * legendreP 0 x = 2 / 3 := by
  rw [integral_legendreP_succ_mul_mul_legendreP 0]; norm_num

/-- AM-06.2 at `J = 1`: `∫₋₁¹ P_2 x P_1 = 4/15`. -/
example : ∫ x in (-1 : ℝ)..1, legendreP 2 x * x * legendreP 1 x = 4 / 15 := by
  rw [integral_legendreP_succ_mul_mul_legendreP 1]; norm_num

/-- The downward case `J′ = J − 1` (written with `J + 1` and `J`) has the same value. -/
example (J : ℕ) : ∫ x in (-1 : ℝ)..1, legendreP J x * x * legendreP (J + 1) x =
    2 * (J + 1) / ((2 * J + 1) * (2 * J + 3)) := by
  rw [← integral_legendreP_succ_mul_mul_legendreP J]
  congr 1; funext x; ring

/-- AM-06.1 at `J = J′ = 3` (parity) and `J = 0`, `J′ = 2`. -/
example : ∫ x in (-1 : ℝ)..1, legendreP 3 x * x * legendreP 3 x = 0 :=
  integral_legendreP_mul_mul_legendreP 3 3 (by omega) (by omega)

example : ∫ x in (-1 : ℝ)..1, legendreP 2 x * x * legendreP 0 x = 0 :=
  integral_legendreP_mul_mul_legendreP 0 2 (by omega) (by omega)

/-- Azimuthal factor for `M = M′ = 2` is `2π`. -/
example : ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((2 - 2 : ℤ) : ℂ) * ϕ) =
    2 * (Real.pi : ℂ) := by
  rw [integral_exp_azimuthal]; simp

end Coelestis.AMOPhysics.RotorSelectionTest
