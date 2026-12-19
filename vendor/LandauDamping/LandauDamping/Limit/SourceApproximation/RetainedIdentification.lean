import LandauDamping.Limit.SourceApproximation.ApproximationCarrier
import LandauDamping.Physical.SourceGaussianCoefficients
import LandauDamping.Book.Independent.SourceNormAgreement
import LandauDamping.Limit.SourceApproximation.CutoffConvergence

/-! # Pointwise identification of the retained source approximation

The physical Gaussian cutoff, its Fourier-mode cutoff, and the coherent moment smoothing are
identified with the internal regularizers applied to the signed retained source coefficients.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

private theorem heatConvolution_const_mul (eps : ℝ) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    heatConvolution eps (fun eta => c * f eta) = fun eta => c * heatConvolution eps f eta := by
  funext eta
  simp only [heatConvolution]
  calc
    (∫ xi, (thetaepsHeat eps xi : ℂ) * (c * f (eta - xi))) =
        ∫ xi, c * ((thetaepsHeat eps xi : ℂ) * f (eta - xi)) := by
      apply integral_congr_ae
      filter_upwards with xi
      ring
    _ = c * ∫ xi, (thetaepsHeat eps xi : ℂ) * f (eta - xi) := integral_const_mul _ _

/-- On every retained moment, the cutoff physical coefficient family is exactly the internal
spatial-and-velocity regularizer of the signed independent source coefficient. -/
theorem sourceApproxCutoffFamily_eq_Jeps_signedRetainedSource
    {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {alpha : Fin d → ℕ} (ha : alpha ∈ IndepMV.multiIdx d m) :
    sourceApproxCutoffFamily eps u alpha =
      Jeps eps (IndepMV.signedRetainedSource m a alpha) := by
  funext k eta
  unfold sourceApproxCutoffFamily
  rw [physCompetitorFamily_apply]
  change (Pieps eps k : ℂ) *
      (((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, alpha i) *
        physMomentCoeff (fun x : X d => IndepMV.sourceGaussianCutoff (eps ^ 2) u
          (fun i => x i)) alpha k eta) = _
  rw [Jeps_eq_Pieps_heatConvolution]
  have hsigned : IndepMV.signedRetainedSource m a alpha k =
      fun xi => (-1 : ℂ) ^ (∑ i, alpha i) * a alpha k xi := by
    funext xi
    exact IndepMV.signedRetainedSource_apply a ha k xi
  rw [hsigned, heatConvolution_const_mul]
  have hphys := D.physMomentCoeff_gaussianCutoff hlam hs hs1 heps heps1 alpha ha k eta
  calc
    (Pieps eps k : ℂ) *
        (((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, alpha i) *
          physMomentCoeff (fun x : X d => IndepMV.sourceGaussianCutoff (eps ^ 2) u
            (fun i => x i)) alpha k eta) =
      (Pieps eps k : ℂ) * (-1 : ℂ) ^ (∑ i, alpha i) *
        (((fourierModeNormalization d : ℝ) : ℂ) *
          physMomentCoeff (fun x : X d => IndepMV.sourceGaussianCutoff (eps ^ 2) u
            (fun i => x i)) alpha k eta) := by ring
    _ = (Pieps eps k : ℂ) * (-1 : ℂ) ^ (∑ i, alpha i) *
        heatConvolution eps (a alpha k) eta := by rw [hphys]
    _ = (Pieps eps k : ℂ) *
        ((-1 : ℂ) ^ (∑ i, alpha i) * heatConvolution eps (a alpha k) eta) := by ring

/-- The all-order physical approximation carrier agrees pointwise, on every retained moment,
with coherent smoothing of the internally regularized signed source family. -/
theorem sourceApproxCarrier_eq_sepsMoment_Jeps_signedRetainedSource
    {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {alpha : Fin d → ℕ} (ha : alpha ∈ IndepMV.multiIdx d m) :
    sourceApproxCarrier eps u alpha =
      sepsMoment eps (fun beta => Jeps eps (IndepMV.signedRetainedSource m a beta)) alpha := by
  classical
  funext k eta
  unfold sourceApproxCarrier sepsMoment
  apply Finset.sum_congr rfl
  intro gamma _
  have hsub : alpha - gamma ∈ IndepMV.multiIdx d m := by
    rw [IndepMV.mem_multiIdx] at ha ⊢
    exact (Finset.sum_le_sum fun i _ => Nat.sub_le (alpha i) (gamma i)).trans ha
  rw [sourceApproxCutoffFamily_eq_Jeps_signedRetainedSource D hlam hs hs1 heps heps1 hsub]

end

end LandauDamping.Limit
