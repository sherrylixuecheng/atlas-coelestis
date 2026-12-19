import LandauDamping.Limit.EpsilonLimit.GlobalTraceEndpoint
import LandauDamping.Limit.DampingLipschitz

/-!
# Polynomial damping from a pinned global scattering bundle

This module connects the generic P15 damping theorem to a `ScatteringData` bundle whose
coefficient and density-derivative carriers are pinned to a global equation family.
-/

namespace LandauDamping.Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox Set

variable {d : ℕ} {P : LDParameters d}
variable {W : LatticeVec d → ℂ} {C_W gamma : ℝ}
variable {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-- A scattering bundle pinned to a global carrier satisfies P15's polynomial density and field
damping estimate, with the summability premise recovered from the bundle's streaming bound. -/
theorem GlobalEquationFamily.damping_of_scatteringData
    (H : GlobalEquationFamily P)
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    (hf : SD.f = H.scatCoeff qtr) (hdt : SD.dtTrace = H.globalDtTrace)
    (hqtr : qtr ≤ Nat.floor P.m) (hqtr2 : 2 + qtr ≤ Nat.floor P.m)
    {q : ℝ} (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange) {t : ℝ} (ht : 0 ≤ t) :
    bareDensityHNorm q (SD.f t 0) t + bareFieldHNorm q W (SD.f t 0) t
      ≤ dampConst d qsup C_W gamma KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) := by
  have hdt0 : ∀ k : LatticeVec d,
      HasDerivWithinAt (fun s => bareTrace (SD.f s 0) s k)
        (SD.dtTrace 0 k) (Set.Ici 0) 0 := by
    intro k
    rw [hf, hdt]
    exact H.hasDerivWithinAt_scatCoeff_trace_zero SD.hqdim hqtr hqtr2 k
  have hsum : ∀ s : ℝ, Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace (SD.f s 0) s k.1‖) ^ 2 := by
    intro s
    have hptw : ∀ k : LatticeVec d,
        (latticeBracket k ^ q * ‖bareTrace (SD.f s 0) s k‖) ^ 2
          ≤ (sobolevGevreyWeight P.sigma (lam P s) P.s k (s • latticeToEuclidean k)
              * ‖bareTrace (SD.f s 0) s k‖) ^ 2 := by
      intro k
      have h1 : latticeBracket k ^ q ≤ latticeBracket k ^ P.sigma :=
        Real.rpow_le_rpow_of_exponent_le (one_le_latticeBracket k) hq.le_sigma
      have h2 : latticeBracket k ^ P.sigma
          ≤ sobolevGevreyWeight P.sigma (lam P s) P.s k (s • latticeToEuclidean k) :=
        Background.latticeBracket_rpow_le_sobolevGevreyWeight_onLine
          (le_trans hq.nonneg hq.le_sigma) (lam_pos P s).le s k
      have h0 : 0 ≤ latticeBracket k ^ q * ‖bareTrace (SD.f s 0) s k‖ :=
        mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
      exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)) 2
    exact (Summable.of_nonneg_of_le (fun k => sq_nonneg _) hptw (SD.hstream s)).subtype _
  exact LandauDamping.Limit.damping_of_scatteringData SD hq hqsup hqm hdt0 hsum ht

end LandauDamping.Limit
