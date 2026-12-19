import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonLicense
import LandauDamping.Limit.EpsilonLimit.HkmClass.EnergyDom
import LandauDamping.Limit.CauchyRepair.EnergyHorizon

/-!
# Closed-horizon energy continuity from the same polynomial envelopes

The envelope already needed for cancellation dominates the weighted square by an integrable
polynomial tail. No endpoint derivative and no additional moment trace is required.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- Single-solution weighted-square majorant attached to a polynomial envelope. -/
def polynomialSquareDom (d : ℕ) (q sigma S : ℝ) (p : CoeffIndex d d) : ℝ :=
  S ^ 2 * mixedBracket p.1 p.2 ^ (-(2 * (sigma - q)))

/-- The polynomial majorant is nonnegative. -/
theorem polynomialSquareDom_nonneg (q sigma S : ℝ) (p : CoeffIndex d d) :
    0 ≤ polynomialSquareDom d q sigma S p :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mixedBracket_nonneg p.1 p.2) _)

/-- Product-space integrability spends only polynomial decay, not velocity moments. -/
theorem integrable_polynomialSquareDom {q sigma : ℝ} (hdecay : (d : ℝ) < sigma - q)
    (S : ℝ) : Integrable (polynomialSquareDom d q sigma S) (coeffMeasure d d) :=
  (integrable_mixedBracket_rpow_neg_coeffMeasure (d := d) hdecay).const_mul (S ^ 2)

/-- A polynomial envelope dominates the weighted square by its corresponding majorant. -/
theorem weighted_square_le_polynomialSquareDom {q sigma S : ℝ} {a : MixedCoeffField d d}
    (hS : 0 ≤ S) (ha : ∀ k eta, mixedBracket k eta ^ sigma * ‖a k eta‖ ≤ S)
    (p : CoeffIndex d d) :
    (sobolevWeight q p.1 p.2 * ‖a p.1 p.2‖) ^ 2 ≤ polynomialSquareDom d q sigma S p := by
  have hb := mixedBracket_pos p.1 p.2
  have hfac : mixedBracket p.1 p.2 ^ (q - sigma) * mixedBracket p.1 p.2 ^ sigma =
      mixedBracket p.1 p.2 ^ q := by
    rw [← Real.rpow_add hb]
    congr 1
    ring
  have he : (mixedBracket p.1 p.2 ^ (q - sigma)) ^ 2 =
      mixedBracket p.1 p.2 ^ (-(2 * (sigma - q))) := by
    rw [pow_two, ← Real.rpow_add hb]
    congr 1
    ring
  have hnonneg : 0 ≤ mixedBracket p.1 p.2 ^ sigma * ‖a p.1 p.2‖ :=
    mul_nonneg (Real.rpow_nonneg hb.le _) (norm_nonneg _)
  have hsq : (mixedBracket p.1 p.2 ^ sigma * ‖a p.1 p.2‖) ^ 2 ≤ S ^ 2 := by
    nlinarith [ha p.1 p.2]
  calc
    _ = (mixedBracket p.1 p.2 ^ (q - sigma)) ^ 2 *
        (mixedBracket p.1 p.2 ^ sigma * ‖a p.1 p.2‖) ^ 2 := by
      rw [sobolevWeight_apply, ← hfac]
      ring
    _ ≤ (mixedBracket p.1 p.2 ^ (q - sigma)) ^ 2 * S ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by rw [he, polynomialSquareDom]; ring

/-- Closed-horizon continuity of the pair energy follows from class time continuity and
the same separate envelopes used by cancellation. -/
theorem continuousOn_sqXlow_unregOn_diff {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {U U' : UnregProfileSolutionOn P W T}
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') {S S' : ℝ}
    (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hU : HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d) S (Nat.floor P.m))
    (hU' : HasPolynomialEnvelopeOn U'.a T (uniqSigma q0 d) S' (Nat.floor P.m)) :
    ContinuousOn (fun t => sqXlow P q0 (U.a t - U'.a t)) (Set.Icc 0 T) := by
  have hdecay : (d : ℝ) < uniqSigma q0 d - q0 := by
    have := CU.hq0.pos
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    unfold uniqSigma
    linarith
  apply continuousOn_sqXlow
  intro alpha halpha
  exact continuousOn_sq_sobolevNormQ_sub_of_dominated q0
    (fun t => U.a t alpha) (fun t => U'.a t alpha) (Set.Icc 0 T)
    (fun t ht => U.hmeas t ht alpha halpha) (fun t ht => U'.hmeas t ht alpha halpha)
    (CU.htime alpha halpha) (CU'.htime alpha halpha)
    (polynomialSquareDom d q0 (uniqSigma q0 d) S)
    (polynomialSquareDom d q0 (uniqSigma q0 d) S')
    (integrable_polynomialSquareDom hdecay S) (integrable_polynomialSquareDom hdecay S')
    (fun t ht p => weighted_square_le_polynomialSquareDom hS (hU t ht alpha halpha) p)
    (fun t ht p => weighted_square_le_polynomialSquareDom hS' (hU' t ht alpha halpha) p)

end
end Limit
end LandauDamping
