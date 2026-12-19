import LandauDamping.Physical.SourceGaussianCutoff
import LandauDamping.Book.Independent.SourceLp
import LandauDamping.Limit.SourceApproximation.FourierCutoff

/-! # Exact synthesis of the physical Gaussian cutoff
The inverse Fourier identity is applied to each lattice mode, then its common Gaussian factor
is pulled out of the convergent source sum. No continuity of source coefficients is needed.
-/

namespace LandauDamping.IndepMV
open CylinderFourier FieldTrace MeasureTheory
noncomputable section
variable {d : ℕ}

/-- Gaussian multiplication preserves literal mixed synthesis by convolution of every fibre. -/
theorem IsMixedSynthesis.gaussianCutoff
    {b : MixedCoeffField d d} {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsMixedSynthesis b u) (hb : ∀ k, Integrable (b k))
    {eps : ℝ} (heps : 0 < eps) :
    IsMixedSynthesis (fun k => Limit.heatConvolution eps (b k))
      (sourceGaussianCutoff (eps ^ 2) u) := by
  intro x v
  change (Real.exp (-(eps ^ 2) * ‖v‖ ^ 2) : ℂ) * u x v = _
  rw [h x v]
  change (Real.exp (-(eps ^ 2) * ‖v‖ ^ 2) : ℂ) *
    (∑' k, inverseVelSlice (b k) v * posChar k x) =
    ∑' k, inverseVelSlice (Limit.heatConvolution eps (b k)) v * posChar k x
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Limit.inverseVelSlice_heatConvolution heps (hb k)]
  ring

/-- Every retained source moment of the physical cutoff has the convolved source coefficient. -/
theorem SourceDatum.gaussianCutoff_moment_synthesis
    {m : ℕ} {lam s : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) (alpha : Fin d → ℕ) (ha : alpha ∈ multiIdx d m) :
    IsMixedSynthesis (fun k => Limit.heatConvolution eps (a alpha k))
      (fun x v => (velMonomial alpha v : ℂ) * sourceGaussianCutoff (eps ^ 2) u x v) := by
  have hb := (D.finite alpha ha).integrable hlam hs
  have hfib : ∀ k, Integrable (a alpha k) := by
    simpa only [Measure.ae_count_iff] using! hb.prod_right_ae
  have hh := (D.synthesis alpha ha).gaussianCutoff hfib heps
  convert hh using 1
  funext x v
  simp only [sourceGaussianCutoff]
  ring

end
end LandauDamping.IndepMV
