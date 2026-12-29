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


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- `ΔJ = 0` is forbidden for the transverse component: `⟨00| sin θ e^{iφ} |00⟩ = 0`. -/
example : sinExpMatrixElement 1 0 0 0 0 = 0 :=
  rotor_sin_selection_rule 1 (Or.inl rfl) 0 0 0 0 (by omega)

/-- `ΔM = 0` is forbidden for `sin θ e^{iφ}` even with `ΔJ = 1`: `⟨10| sin θ e^{iφ} |00⟩ = 0`. -/
example : sinExpMatrixElement 1 1 0 0 0 = 0 :=
  rotor_sin_selection_rule 1 (Or.inl rfl) 0 1 0 0 (by omega)

/-- `ΔJ = 2` is forbidden for `sin θ e^{−iφ}`: `⟨2,−1| sin θ e^{−iφ} |0,0⟩ = 0`. -/
example : sinExpMatrixElement (-1) 2 (-1) 0 0 = 0 :=
  rotor_sin_selection_rule (-1) (Or.inr rfl) 0 2 0 (-1) (by omega)

/-- The hypotheses of the transverse polar rule hold together: `J = 0`, `J′ = 2`, `M′ = M + 1`. -/
example : ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 2 1 x * Real.sqrt (1 - x ^ 2) *
    ForMathlib.assocLegendre 0 0 x = 0 :=
  integral_assocLegendre_mul_sqrt_mul_assocLegendre 0 2 0 1 (Or.inl rfl) (by omega) (by omega)

/-- The factorization hypotheses hold for `J = J′ = 1`, `M = 0`, `M′ = 1`, `s = 1`. -/
example : sinExpMatrixElement 1 1 1 1 0 =
    ((ylmNorm 1 1 * ylmNorm 1 0 *
        ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 1 1 x * Real.sqrt (1 - x ^ 2) *
          ForMathlib.assocLegendre 1 0 x : ℝ) : ℂ) *
      ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((0 + 1 - 1 : ℤ) : ℂ) * ϕ) :=
  sinExpMatrixElement_eq 1 1 1 0 1 (by simp) (by simp)

/-- `P_1^1(x) = −√(1 − x²)` from the Rodrigues definition (Condon–Shortley phase). -/
private theorem assocLegendre_one_one (x : ℝ) :
    ForMathlib.assocLegendre 1 1 x = -Real.sqrt (1 - x ^ 2) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ForMathlib.assocLegendre_eq_polyDeriv 1 1 le_rfl]
  have h : derivative^[1 + 1] ((X ^ 2 - 1 : ℝ[X]) ^ 1) = C 2 := by
    simp only [pow_one, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul,
      derivative_C, derivative_X_pow]
    simp
  rw [h, eval_C]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one]
  ring

/-- `P_2^1(x) = −3 x √(1 − x²)` from the Rodrigues definition. -/
private theorem assocLegendre_two_one (x : ℝ) :
    ForMathlib.assocLegendre 2 1 x = -3 * x * Real.sqrt (1 - x ^ 2) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ForMathlib.assocLegendre_eq_polyDeriv 2 1 (by norm_num)]
  have hw : (X ^ 2 - 1 : ℝ[X]) ^ 2 = X ^ 4 - C 2 * X ^ 2 + 1 := by
    simp only [C_ofNat]; ring
  have h : derivative^[2 + 1] ((X ^ 2 - 1 : ℝ[X]) ^ 2) = C 24 * X := by
    rw [hw]
    simp only [iterate_map_add, iterate_map_sub, iterate_derivative_C_mul,
      iterate_derivative_X_pow_eq_C_mul, iterate_derivative_one (show 0 < 2 + 1 by norm_num)]
    norm_num [Nat.descFactorial]
  rw [h, eval_mul, eval_C, eval_X]
  ring

/-- Independent known answer for AM-06.11 at `J = k = 1`: `P_2^1 x P_1^1 = 3 x² (1 − x²)`, whose
integral over `[−1, 1]` is `4/5`. -/
example : ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 2 1 x * x * ForMathlib.assocLegendre 1 1 x =
    4 / 5 := by
  have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, ForMathlib.assocLegendre 2 1 x * x *
      ForMathlib.assocLegendre 1 1 x = 3 * x ^ 2 - 3 * x ^ 4 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [assocLegendre_two_one, assocLegendre_one_one]
    have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    linear_combination (3 * x ^ 2) * hs
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _

/-- AM-06.11 at `J = k = 1` gives the same `4/5`. -/
example : ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 2 1 x * x * ForMathlib.assocLegendre 1 1 x =
    4 / 5 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, integral_assocLegendre_succ_mul_mul_assocLegendre 1 1 le_rfl]
  norm_num [Nat.factorial]

/-- AM-06.12 at `M = 0` agrees with the separately proved AM-06.7. -/
example (J : ℕ) : cosMatrixElement (J + 1) 0 J 0 =
    ((Real.sqrt ((((J : ℝ) + 1) ^ 2 - ((0 : ℤ) : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) : ℝ) : ℂ) :=
  cosMatrixElement_succ J 0 (by simp)

example (J : ℕ) : Real.sqrt ((((J : ℝ) + 1) ^ 2 - ((0 : ℤ) : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) =
    (J + 1) / Real.sqrt ((2 * J + 1) * (2 * J + 3)) := by
  rw [Int.cast_zero, sq (0 : ℝ), mul_zero, sub_zero, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by positivity)]

/-- AM-06.12 at `J = 1`, `M = ±1`: `⟨2, ±1| cos θ |1, ±1⟩ = √(1/5)`, in particular nonzero. -/
example : cosMatrixElement 2 1 1 1 = ((Real.sqrt (1 / 5) : ℝ) : ℂ) := by
  rw [cosMatrixElement_succ 1 1 (by simp)]; norm_num

example : cosMatrixElement 2 (-1) 1 (-1) = ((Real.sqrt (1 / 5) : ℝ) : ℂ) := by
  rw [cosMatrixElement_succ 1 (-1) (by simp)]; norm_num

/-- Independent known answer for AM-06.13 at `J = k = 0`: `P_1^1 √(1 − x²) P_0^0 = −(1 − x²)`,
whose integral over `[−1, 1]` is `−4/3`. -/
example : ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 1 1 x * Real.sqrt (1 - x ^ 2) *
    ForMathlib.assocLegendre 0 0 x = -(4 / 3) := by
  have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, ForMathlib.assocLegendre 1 1 x * Real.sqrt (1 - x ^ 2) *
      ForMathlib.assocLegendre 0 0 x = x ^ 2 - 1 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [assocLegendre_one_one, show ForMathlib.assocLegendre 0 0 x = 1 from legendreP_zero x]
    have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    linear_combination -hs
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub, integral_pow]
  · norm_num
  · exact (continuous_pow 2).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

/-- AM-06.13 at `J = k = 0` gives the same `−4/3`. -/
example : ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 1 1 x * Real.sqrt (1 - x ^ 2) *
    ForMathlib.assocLegendre 0 0 x = -(4 / 3) := by
  have h := integral_assocLegendre_succ_succ_mul_sqrt_mul_assocLegendre 0 0 le_rfl
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- AM-06.14 at `J = 1`, `k = 0`: `∫₋₁¹ P_1^1 √(1 − x²) P_2^0 = 4/15`. -/
example : ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre 1 ((0 + 1 : ℕ) : ℤ) x *
    Real.sqrt (1 - x ^ 2) * ForMathlib.assocLegendre (1 + 1) ((0 : ℕ) : ℤ) x = 4 / 15 := by
  rw [integral_assocLegendre_mul_sqrt_mul_assocLegendre_succ 1 0 le_rfl]
  norm_num [Nat.factorial]

/-- AM-06.15 at `J = M = 0`: `⟨1, 1| sin θ e^{iφ} |0, 0⟩ = −√(2/3)`, in particular nonzero. -/
private theorem sinExp_one_one_zero_zero :
    sinExpMatrixElement 1 1 1 0 0 = ((-Real.sqrt (2 / 3) : ℝ) : ℂ) := by
  have h := sinExpMatrixElement_succ_plus 0 0 (by simp)
  norm_num at h ⊢
  rw [h]

example : sinExpMatrixElement 1 1 1 0 0 ≠ 0 := by
  rw [sinExp_one_one_zero_zero, Ne, Complex.ofReal_eq_zero]
  exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- AM-06.16 at `J = 0`, `M = −1`: `⟨0, 0| sin θ e^{iφ} |1, −1⟩ = √(2/3)`. -/
example : sinExpMatrixElement 1 0 0 1 (-1) = ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
  have h := sinExpMatrixElement_pred_plus 0 (-1) (by simp)
  norm_num at h ⊢
  rw [h]

/-- AM-06.17 at `J = M = 0`: `⟨1, −1| sin θ e^{−iφ} |0, 0⟩ = √(2/3)`. -/
example : sinExpMatrixElement (-1) 1 (-1) 0 0 = ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
  have h := sinExpMatrixElement_succ_minus 0 0 (by simp)
  norm_num at h ⊢
  rw [h]

/-- AM-06.18 at `J = 0`, `M = 1`: `⟨0, 0| sin θ e^{−iφ} |1, 1⟩ = −√(2/3)`. -/
example : sinExpMatrixElement (-1) 0 0 1 1 = ((-Real.sqrt (2 / 3) : ℝ) : ℂ) := by
  have h := sinExpMatrixElement_pred_minus 0 1 (by simp)
  norm_num at h ⊢
  rw [h]

/-- Hermiticity check between independently proved theorems: `⟨J+1, M+1| sin θ e^{iφ} |J, M⟩`
(AM-06.15) equals `⟨J, M| sin θ e^{−iφ} |J+1, M+1⟩` (AM-06.18 at `M + 1`), both real. -/
example (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    sinExpMatrixElement 1 (J + 1) (M + 1) J M = sinExpMatrixElement (-1) J M (J + 1) (M + 1) := by
  have h := sinExpMatrixElement_pred_minus J (M + 1) (by simpa using hM)
  rw [show M + 1 - 1 = M by ring] at h
  rw [sinExpMatrixElement_succ_plus J M hM, h]
  push_cast
  ring_nf

/-- AM-06.19 at `J = M = 0`: `⟨0, 0| cos θ |1, 0⟩ = √(1/3)`, matching `⟨1, 0| cos θ |0, 0⟩`. -/
example : cosMatrixElement 0 0 1 0 = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := by
  have h := cosMatrixElement_pred 0 0 (by simp)
  norm_num at h ⊢
  rw [h]


/-- AM-06.21 known answer: with `ħ = 1`, `I = 1/2` (so `B = ħ²/(2I) = 1`), `H Y_1^0 = 2 Y_1^0`. -/
example : rotorHamiltonian (1 / 2) 1 (QM.AngularMomentum.SphericalHarmonics.Ylm 1 0) =
    (2 : ℂ) • QM.AngularMomentum.SphericalHarmonics.Ylm 1 0 := by
  rw [rotorHamiltonian_Ylm]
  norm_num

/-- AM-06.20 applies to the ground state: `Y_0^0` has energy `0` for any `I`, `ħ`. -/
example (I ħ : ℝ) : rotorHamiltonian I ħ (QM.AngularMomentum.SphericalHarmonics.Ylm 0 0) = 0 := by
  rw [rotorHamiltonian_harmonic I ħ (QM.AngularMomentum.SphericalHarmonics.Ylm_mem_harmonic 0 0)]
  simp

/-- AM-06.22 at `J = 2`: the `d` level is five-fold degenerate. -/
example (I ħ : ℝ) : Module.finrank ℂ (QM.AngularMomentum.harmonic 2) = 5 :=
  (rotor_level_degeneracy I ħ 2).2

/-- AM-06.22 non-vacuity: `Y_2^{−1}` lies in the `J = 2` eigenspace. -/
example (I ħ : ℝ) : QM.AngularMomentum.SphericalHarmonics.Ylm 2 (-1) ∈
    Module.End.eigenspace (rotorHamiltonian I ħ) ((ħ ^ 2 / (2 * I) * ((2 : ℕ) * ((2 : ℕ) + 1)) : ℝ) : ℂ) :=
  (rotor_level_degeneracy I ħ 2).1 (QM.AngularMomentum.SphericalHarmonics.Ylm_mem_harmonic 2 (-1))

/-- AM-06.23: the hypotheses hold for `I = ħ = 1`, and the `J = 1` and `J = 2` levels differ. -/
example : ¬ ((1 : ℝ) ^ 2 / (2 * 1) * ((1 : ℕ) * ((1 : ℕ) + 1)) =
    (1 : ℝ) ^ 2 / (2 * 1) * ((2 : ℕ) * ((2 : ℕ) + 1))) := fun h =>
  absurd (rotor_energy_injective one_ne_zero one_ne_zero h) (by norm_num)

/-- AM-06.24 known answer: with `ħ = I = 1` the `J = 2 → 3` line has energy `3 = 2B (J+1)`,
`B = 1/2`, and a nonzero dipole element for `M = −2`. -/
example : cosMatrixElement 3 (-2) 2 (-2) ≠ 0 ∧
    (1 : ℝ) ^ 2 / (2 * 1) * (((2 + 1 : ℕ) : ℝ) * ((2 + 1 : ℕ) + 1)) -
      (1 : ℝ) ^ 2 / (2 * 1) * (((2 : ℕ) : ℝ) * ((2 : ℕ) + 1)) = 3 := by
  obtain ⟨h1, h2⟩ := rotor_absorption_line 1 1 one_ne_zero 2 (-2) (by norm_num)
  refine ⟨h1, ?_⟩
  rw [h2]; norm_num

end Coelestis.AMOPhysics.RotorSelectionTest
