import LandauDamping.Physical.SourceGaussianSynthesis
import LandauDamping.Book.Independent.SourceReconstruction
import LandauDamping.Physical.Inversion
import LandauDamping.Physical.CompetitorBracket
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion
import LandauDamping.Limit.SourceApproximation.HeatPointwise
import LandauDamping.Limit.DatumBridge.SchwartzVelocity

/-! # Coefficient identification for synthesized Gaussian source moments -/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

namespace IndepMV

variable {d : ℕ}

/-- A mixed synthesis with Gevrey-decaying coefficients is inverted by the physical coefficient
map, with exactly the spatial normalization carried by `fourierMode`. -/
theorem IsMixedSynthesis.physCoeff_eq
    {b : MixedCoeffField d d}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {C lam s : ℝ} (h : IsMixedSynthesis b u)
    (hdec : Limit.HasMixedGevreyDecay b C lam s)
    (hint : ∀ x : X d, Integrable (u x) volume)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (fourierModeNormalization d : ℂ) * Limit.physCoeff u k eta = b k eta := by
  have hrec : ∀ x : X d, ∀ v : EuclideanSpace ℝ (Fin d),
      Limit.profileReconstruction b x v = (fourierModeNormalization d : ℂ) * u x v := by
    intro x v
    rw [hdec.profileReconstruction_eq_tsum x v, h x v]
    simp_rw [fourierMode_eq_normalization_posChar]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro l
    rw [Limit.velocitySynthesis_def, Limit.velocitySynthesisNormalization]
    simp only [velocityMode_eq_velChar]
    push_cast
    ring
  have hsyn : ∀ x : X d,
      Integrable (Limit.velocitySynthesis (Limit.latticeProfile b x)) volume := by
    intro x
    rw [show Limit.velocitySynthesis (Limit.latticeProfile b x) =
        fun v => (fourierModeNormalization d : ℂ) * u x v by
      funext v
      rw [← Limit.profileReconstruction_def]
      exact hrec x v]
    exact (hint x).const_mul _
  have hinv := Limit.physCoeff_profileReconstruction hdec hsyn k eta
  have hfun : Limit.profileReconstruction b =
      fun x v => (fourierModeNormalization d : ℂ) * u x v := by
    funext x v
    exact hrec x v
  rw [hfun] at hinv
  rw [Limit.physCoeff_const_mul] at hinv
  exact hinv

/-- Every retained physical moment coefficient of the Gaussian-cutoff source is the heat
convolution of the corresponding independent source coefficient. -/
theorem SourceDatum.physMomentCoeff_gaussianCutoff
    {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (alpha : Fin d → ℕ) (ha : alpha ∈ multiIdx d m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (fourierModeNormalization d : ℂ) *
        Limit.physMomentCoeff
          (fun x : X d => sourceGaussianCutoff (eps ^ 2) u (fun i => x i)) alpha k eta
      = Limit.heatConvolution eps (a alpha k) eta := by
  obtain ⟨C, hdec⟩ :=
    (D.finite alpha ha).hasMixedGevreyDecay_heatConvolution heps heps1 hlam hs hs1
  have hsyn := D.gaussianCutoff_moment_synthesis hlam hs heps alpha ha
  have hsyn' : IsMixedSynthesis (fun k => Limit.heatConvolution eps (a alpha k))
      (fun x : X d => fun v => Limit.physMoment alpha
        (fun y : X d => sourceGaussianCutoff (eps ^ 2) u (fun i => y i)) (x, v)) := by
    convert hsyn using 1
    funext x v
    simp only [Limit.physMoment_apply]
    congr 1
    unfold CylinderFourier.velMonomial velMonomial
    push_cast
    rfl
  have hint : ∀ x : X d, Integrable
      (fun v => Limit.physMoment alpha
        (fun y : X d => sourceGaussianCutoff (eps ^ 2) u (fun i => y i)) (x, v)) volume := by
    intro x
    let G : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
      Limit.velMomentSchwartz alpha
        (D.gaussianCutoffFibreSchwartz hlam hs (eps ^ 2) (sq_pos_of_pos heps)
          (xToEuclidean x))
    have hG : Integrable (G : EuclideanSpace ℝ (Fin d) → ℂ) volume := G.integrable
    convert hG using 1
    funext v
    have hx : (fun i => (xToEuclidean x) i) = fun i => x i := by
      funext i
      simpa [euclideanToX] using congrFun (euclideanToX_xToEuclidean x) i
    simp only [Limit.physMoment_apply, G, Limit.velMomentSchwartz_apply,
      D.gaussianCutoffFibreSchwartz_apply]
    rw [hx]
  exact hsyn'.physCoeff_eq hdec hint k eta

end IndepMV

end

end LandauDamping
