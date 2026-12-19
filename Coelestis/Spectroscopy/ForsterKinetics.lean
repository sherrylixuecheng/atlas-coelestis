import PhotoLean.Forster.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SP-18 · Förster dipole coupling and branching efficiency

In a fixed electrostatic geometry the real point-dipole matrix element is its
azimuthal orientation amplitude times the distance-independent coupling
constant divided by the cube of the separation. The weak-coupling rate law
takes a distance-independent spectral-overlap multiplier times its square.
Integrating the transfer flux from a unit donor population with two competing
constant decay channels yields the Förster efficiency. This assumes weak
incoherent transfer, exponential survival and fixed geometry and overlap.
-/
namespace Coelestis.Spectroscopy

open MeasureTheory

/-- The real electrostatic coupling in azimuthal coordinates. -/
noncomputable def forsterDipoleCoupling (D θD θA φ R : ℝ) : ℝ :=
  D * (Real.sin θD * Real.sin θA * Real.cos φ - 2 * Real.cos θD * Real.cos θA) / R ^ 3

/-- Squaring a dipolar matrix element in a fixed-overlap rate law yields the
inverse-sixth distance law with PhotoLean's squared orientation factor. -/
theorem forster_rate_from_dipoles {kD S R : ℝ} (hkD : 0 < kD) (_hS : 0 ≤ S)
    (hR : 0 < R) (D θD θA φ : ℝ) :
    S * forsterDipoleCoupling D θD θA φ R ^ 2 =
      PhotoLean.Forster.fretRate (1 / kD)
        (S * D ^ 2 * PhotoLean.Forster.kappaSq θD θA φ / kD) R := by
  unfold forsterDipoleCoupling PhotoLean.Forster.fretRate PhotoLean.Forster.kappaSq
  rw [div_pow, mul_pow]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp

/-- Integrating the transfer-channel flux gives the Förster efficiency. -/
theorem forster_efficiency_from_flux {kD S R : ℝ} (hkD : 0 < kD) (hS : 0 ≤ S)
    (hR : 0 < R) (D θD θA φ : ℝ) :
    let kF := S * forsterDipoleCoupling D θD θA φ R ^ 2
    (∫ t : ℝ in Set.Ioi 0, kF * Real.exp (-(kD + kF) * t)) =
      PhotoLean.Forster.fretEff6
        (S * D ^ 2 * PhotoLean.Forster.kappaSq θD θA φ / kD) R := by
  dsimp only
  set kF := S * forsterDipoleCoupling D θD θA φ R ^ 2 with hkF
  have hF : 0 ≤ kF := mul_nonneg hS (sq_nonneg _)
  have hTotal := add_pos_of_pos_of_nonneg hkD hF
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hTotal)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hRate : kF = (S * D ^ 2 * PhotoLean.Forster.kappaSq θD θA φ / kD) * kD / R ^ 6 := by
    rw [hkF, forster_rate_from_dipoles hkD hS hR]
    unfold PhotoLean.Forster.fretRate
    field_simp
  set c := S * D ^ 2 * PhotoLean.Forster.kappaSq θD θA φ / kD
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg (mul_nonneg hS (sq_nonneg _)) (sq_nonneg _)) hkD.le
  have hR6 : 0 < R ^ 6 := pow_pos hR 6
  have hDen : 0 < c + R ^ 6 := add_pos_of_nonneg_of_pos hc hR6
  unfold PhotoLean.Forster.fretEff6
  rw [mul_one_div]
  apply (div_eq_div_iff hTotal.ne' hDen.ne').2
  have hFEq : kF * R ^ 6 = c * kD := by
    rw [hRate, div_mul_cancel₀ _ hR6.ne']
  linarith only [hFEq]

end Coelestis.Spectroscopy
