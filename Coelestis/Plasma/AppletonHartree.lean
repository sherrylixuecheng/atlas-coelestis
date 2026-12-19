import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Cold magnetized plasma dispersion and cutoffs (PL-22)

The wave matrix is the collisionless cold-plasma Stix dielectric tensor minus the
transverse Maxwell term. The magnetic field points along z. The wavevector lies in
the xz plane with sine s and cosine c and squared refractive index x. Expanding its
determinant gives the Appleton–Hartree polynomial. Its parallel and perpendicular
factorizations identify the R/L and O/X dispersion branches. For an electron-only
response away from the poles, the positive cutoff frequencies follow by completing
squares. The parameters q and b are the squared electron plasma frequency and the
nonnegative electron cyclotron frequency, respectively.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped Matrix

/-- The plane-wave matrix in a cold homogeneous magnetized plasma. -/
noncomputable def coldPlasmaWaveMatrix (S D P s c x : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![(S - x * c^2 : ℝ), -Complex.I * (D : ℂ), (x * s * c : ℝ)],
    ![Complex.I * (D : ℂ), (S - x : ℝ), 0],
    ![(x * s * c : ℝ), 0, (P - x * s^2 : ℝ)]]

/-- Appleton–Hartree determinant with R L = S² - D². -/
theorem coldPlasma_det (S D P s c x : ℝ) (_hangle : s^2 + c^2 = 1) :
    (coldPlasmaWaveMatrix S D P s c x).det =
      (((S * s^2 + P * c^2) * x^2 -
        ((S^2 - D^2) * s^2 + P * S * (1 + c^2)) * x + P * (S^2 - D^2) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp [coldPlasmaWaveMatrix]
  linear_combination ((P : ℂ) - x * (s : ℂ)^2) * (D : ℂ)^2 * Complex.I_sq

/-- A nonzero polarization exists exactly at an Appleton–Hartree root. -/
theorem coldPlasma_dispersion (S D P s c x : ℝ) (hangle : s^2 + c^2 = 1) :
    (∃ E : Fin 3 → ℂ, E ≠ 0 ∧ coldPlasmaWaveMatrix S D P s c x *ᵥ E = 0) ↔
      (S * s^2 + P * c^2) * x^2 -
        ((S^2 - D^2) * s^2 + P * S * (1 + c^2)) * x + P * (S^2 - D^2) = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff, coldPlasma_det _ _ _ _ _ _ hangle, Complex.ofReal_eq_zero]

/-- Parallel propagation separates the longitudinal factor from the R and L waves. -/
theorem coldPlasma_parallel (S D P x : ℝ) :
    (coldPlasmaWaveMatrix S D P 0 1 x).det =
      ((P * (S + D - x) * (S - D - x) : ℝ) : ℂ) := by
  rw [coldPlasma_det _ _ _ _ _ _ (by norm_num)]
  push_cast
  ring

/-- Perpendicular propagation gives the ordinary and extraordinary factors. -/
theorem coldPlasma_perpendicular (S D P x : ℝ) :
    (coldPlasmaWaveMatrix S D P 1 0 x).det =
      (((P - x) * (S^2 - D^2 - S * x) : ℝ) : ℂ) := by
  rw [coldPlasma_det _ _ _ _ _ _ (by norm_num)]
  push_cast
  ring

/-- Away from dielectric poles, the parallel R/L and perpendicular O/X cutoff
conditions reduce to the three supplied electron-plasma frequency factors. -/
theorem coldPlasma_electronCutoffs (ω q b : ℝ) (hω : 0 < ω) (hq : 0 < q)
    (hcycl : ω ≠ b) (hb : 0 ≤ b) :
    let R := 1 - q / (ω * (ω - b))
    let L := 1 - q / (ω * (ω + b))
    let P := 1 - q / ω^2
    (R = 0 ↔ ω = (Real.sqrt (b^2 + 4 * q) + b) / 2) ∧
    (L = 0 ↔ ω = (Real.sqrt (b^2 + 4 * q) - b) / 2) ∧
    (P = 0 ↔ ω = Real.sqrt q) := by
  dsimp
  have hr : ω * (ω - b) ≠ 0 := mul_ne_zero hω.ne' (sub_ne_zero.mpr hcycl)
  have hl : ω * (ω + b) ≠ 0 := mul_ne_zero hω.ne' (by positivity)
  have hp : ω^2 ≠ 0 := pow_ne_zero _ hω.ne'
  have frac (y : ℝ) (hy : y ≠ 0) : 1 - q / y = 0 ↔ y = q := by
    rw [sub_eq_zero, eq_comm, div_eq_iff hy, one_mul, eq_comm]
  rw [frac _ hr, frac _ hl, frac _ hp]
  let d := Real.sqrt (b^2 + 4 * q)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd : d^2 = b^2 + 4 * q := Real.sq_sqrt (by positivity)
  have hdb : b < d := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb hd0)]
  have hqr : (Real.sqrt q)^2 = q := Real.sq_sqrt hq.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have hf : (2 * ω - b - d) * (2 * ω - b + d) = 0 := by
      linear_combination 4 * h - hd
    have hpos : 0 < 2 * ω - b + d := by linarith
    change ω = (d + b) / 2
    linarith [(mul_eq_zero.mp hf).resolve_right hpos.ne']
  · change ω = (d + b) / 2 → _
    intro h
    rw [h]
    linear_combination hd / 4
  · intro h
    have hf : (2 * ω + b - d) * (2 * ω + b + d) = 0 := by
      linear_combination 4 * h - hd
    have hpos : 0 < 2 * ω + b + d := by linarith
    change ω = (d - b) / 2
    linarith [(mul_eq_zero.mp hf).resolve_right hpos.ne']
  · change ω = (d - b) / 2 → _
    intro h
    rw [h]
    linear_combination hd / 4
  · intro h
    exact (Real.sqrt_sq hω.le).symm.trans (congrArg Real.sqrt h)
  · rintro rfl
    exact hqr

end Coelestis.Plasma
