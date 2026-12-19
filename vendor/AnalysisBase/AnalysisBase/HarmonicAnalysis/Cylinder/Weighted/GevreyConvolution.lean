import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities

/-!
# Sobolev--Gevrey weights under velocity convolution

The pointwise transport estimate in this file is the weight-theoretic input to weighted Young
inequalities for convolution in the velocity frequency.  It is independent of any particular
kernel.
-/

namespace CylinderFourier

open scoped Real

variable {d n : ℕ}

/-- A sublinear Gevrey weight can be transported through an additive velocity convolution.

The spatial frequency is unchanged.  The cost of moving from `eta - zeta` to `eta` is the pure
velocity weight `exp (lam * ‖zeta‖^s)`, with constant one. -/
theorem sobolevGevreyWeight_zero_transport_velocity {lam s : ℝ}
    (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (k : Fin d → ℤ) (eta zeta : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight 0 lam s k eta
      ≤ sobolevGevreyWeight 0 lam s k (eta - zeta)
          * Real.exp (lam * mixedBracket (0 : Fin d → ℤ) zeta ^ s) := by
  have hbracket : mixedBracket k eta
      ≤ mixedBracket k (eta - zeta) + mixedBracket (0 : Fin d → ℤ) zeta := by
    have hadd := mixedBracket_add_le k (0 : Fin d → ℤ) (eta - zeta) zeta
    simpa only [add_zero, sub_add_cancel] using hadd
  have hrpow : mixedBracket k eta ^ s
      ≤ mixedBracket k (eta - zeta) ^ s + mixedBracket (0 : Fin d → ℤ) zeta ^ s := by
    calc
      mixedBracket k eta ^ s
          ≤ (mixedBracket k (eta - zeta) + mixedBracket (0 : Fin d → ℤ) zeta) ^ s :=
        Real.rpow_le_rpow (mixedBracket_nonneg k eta) hbracket hs0
      _ ≤ mixedBracket k (eta - zeta) ^ s + mixedBracket (0 : Fin d → ℤ) zeta ^ s :=
        Real.rpow_add_le_add_rpow (mixedBracket_nonneg k (eta - zeta))
          (mixedBracket_nonneg (0 : Fin d → ℤ) zeta) hs0 hs1
  rw [sobolevGevreyWeight_sigma_zero, sobolevGevreyWeight_sigma_zero, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

end CylinderFourier
