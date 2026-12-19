import LandauDamping.Physical.ReconstructionInjective
import LandauDamping.Physical.Inversion
import LandauDamping.Physical.CompetitorFibre
import LandauDamping.Physical.CompetitorBracket

/-! # Identifying physical coefficients from independent synthesis -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section
variable {d K L : ℕ}

/-- Independent mixed synthesis by a Gevrey coefficient field determines the physical analysis
coefficients of a periodic physical-class function, with the exact spatial normalization. -/
theorem fourierModeNormalization_mul_physCoeff_eq_of_isMixedSynthesis
    (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K)
    (hL : d < 2 * L) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {b : MixedCoeffField d d} {C lam s : ℝ}
    (hper : ∀ v, PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (hb : HasMixedGevreyDecay b C lam s)
    (hsynth : IndepMV.IsMixedSynthesis b u) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    (fourierModeNormalization d : ℂ) * physCoeff u k eta = b k eta := by
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hs := (IndepMV.isMixedSynthesis_iff_profileReconstruction hb u).mp hsynth
  have hrecon : profileReconstruction b = fun x v =>
      (fourierModeNormalization d : ℂ) * u x v := by
    funext x v
    have hx := hs x v
    field_simp [hnu] at hx
    simpa only [mul_comm] using hx.symm
  have hint : ∀ x : X d,
      Integrable (velocitySynthesis (latticeProfile b x)) volume := by
    intro x
    change Integrable (profileReconstruction b x) volume
    rw [congrFun hrecon x]
    exact (integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL hper hu x).const_mul _
  have hinv := physCoeff_profileReconstruction hb hint k eta
  rw [hrecon, physCoeff_const_mul] at hinv
  exact hinv

end

end LandauDamping.Limit
