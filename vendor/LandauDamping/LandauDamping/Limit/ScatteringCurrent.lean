import LandauDamping.Limit.ScatteringData

/-! # Signed moments and coefficient current
The conversion is algebraic; identification with physical synthesis remains separate.
-/
namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox
variable {d : ℕ}

/-- Convert a stored signed moment to the unsigned coefficient convention. -/
noncomputable def unsignedMomentCoeff (a : (Fin d → ℕ) → MixedCoeffField d d)
    (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  fun k eta => (-1 : ℂ) ^ (∑ j, alpha j) * a alpha k eta

/-- The coefficient current obtained by negating the stored first moments. -/
noncomputable def signedCurrentCoeff (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (t : ℝ) (k : LatticeVec d) (j : Fin d) : ℂ :=
  -bareTrace (a t (Pi.single j 1)) t k

/-- Sign conversion preserves every coefficient norm. -/
theorem norm_unsignedMomentCoeff (a : (Fin d → ℕ) → MixedCoeffField d d)
    (alpha : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖unsignedMomentCoeff a alpha k eta‖ = ‖a alpha k eta‖ := by
  simp [unsignedMomentCoeff]

/-- Algebraic form of `lem:P15-continuity` on positive time; synthesis remains separate. -/
theorem ScatteringData.continuity_equation_signedCurrent
    {P : LDParameters d} {W : LatticeVec d → ℂ}
    {C_W gamma KRho KEner eps0 CDuh : ℝ} {Nscat mrange qtr : ℕ}
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 < t) (k : LatticeVec d) :
    deriv (fun s => bareTrace (SD.f s 0) s k) t =
      -Complex.I * ∑ j : Fin d, (k j : ℂ) * signedCurrentCoeff SD.f t k j := by
  rw [SD.continuity_equation ht k]
  simp [signedCurrentCoeff, Finset.sum_neg_distrib]

/-- A pointwise proof with a positive Sobolev buffer exceeds the top-order budget. -/
theorem pointwise_scattering_budget_impossible {m q d : ℕ} (hd : 1 ≤ d)
    (hq : d < 2 * q) (hm : 1 ≤ m) : ¬ (m - 1 + 1 + q ≤ m) := by
  omega

end LandauDamping.Limit
