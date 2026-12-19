import LandauDamping.Physical.DensityContinuity
import LandauDamping.Physical.VelocityIntegral
import LandauDamping.Physical.Analysis
import LandauDamping.Book.Independent.Core
import LandauDamping.Physical.SourceMassMode

/-! # Fourier synthesis of the literal physical density -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section
variable {d K L : ℕ}

/-- The box Fourier coefficients of the literal velocity density are absolutely summable. -/
theorem summable_norm_boxCoeff_density_of_memPhysHkEll
    (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K)
    (hL : d < 2 * L) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v, PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    Summable fun k : LatticeVec d => ‖boxCoeff (fun x => ∫ v, u x v) k‖ := by
  simpa only [boxCoeff_velocityIntegral] using
    summable_norm_physCoeff_of_memPhysHkEll N hN1 hNd hNK hL hper hu 0

/-- The literal velocity density is reconstructed by the zero-velocity-frequency physical
coefficients, with the repository's normalized spatial characters. -/
theorem hasSum_physCoeff_zero_fourierMode_density_of_memPhysHkEll
    (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K)
    (hL : d < 2 * L) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v, PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (x : X d) :
    HasSum (fun k : LatticeVec d => physCoeff u k 0 * fourierMode k x)
      (∫ v, u x v) := by
  have hc := continuous_density_of_memPhysHkEll N hN1 hNd hNK hL hper hu
  have hp : PeriodicX2pi (fun y : X d => ∫ v, u y v) := by
    intro n y
    apply integral_congr_ae
    filter_upwards with v
    exact hper v n y
  simpa only [boxCoeff_velocityIntegral] using
    hasSum_boxCoeff_fourierMode hc hp
      (summable_norm_boxCoeff_density_of_memPhysHkEll N hN1 hNd hNK hL hper hu) x

/-- In the independent statement's unnormalized spatial-character convention, the density
coefficient is the spatial normalization times the physical zero-frequency coefficient. -/
theorem isTorusSynthesis_density_of_memPhysHkEll
    (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K)
    (hL : d < 2 * L) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v, PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    IndepMV.IsTorusSynthesis
      (fun k => (fourierModeNormalization d : ℂ) * physCoeff u k 0)
      (fun x => ∫ v, u x v) := by
  intro x
  change (∫ v, u x v) = _
  calc
    (∫ v, u x v) = ∑' k, physCoeff u k 0 * fourierMode k x :=
      (hasSum_physCoeff_zero_fourierMode_density_of_memPhysHkEll
        N hN1 hNd hNK hL hper hu x).tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro k
      change physCoeff u k 0 * ((fourierModeNormalization d : ℂ) * IndepMV.posChar k x) =
        ((fourierModeNormalization d : ℂ) * physCoeff u k 0) * IndepMV.posChar k x
      ring

/-- The literal total mass is the box volume times the independent density zero mode. -/
theorem sourceTotalMass_eq_boxVolume_mul_densityCoeff
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (Function.uncurry u) (physProdMeasure d)) :
    IndepMV.sourceTotalMass u = ((((2 * Real.pi) ^ d : ℝ) : ℂ)) *
      ((fourierModeNormalization d : ℂ) * physCoeff u 0 0) := by
  have hmode := IndepMV.fourierModeNormalization_mul_physCoeff_zero hu
  rw [hmode]
  have hreal : (2 * Real.pi) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hne : ((((2 * Real.pi) ^ d : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hreal
  field_simp

end

end LandauDamping.Limit
