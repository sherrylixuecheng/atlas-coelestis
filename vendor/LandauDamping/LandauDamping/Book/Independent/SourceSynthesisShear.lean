import LandauDamping.Book.Independent.ScatteringProfile

/-! # Shear covariance of normalized source synthesis -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace MeasureTheory PeriodicBox Limit
open scoped FourierTransform

noncomputable section

variable {d : ℕ}

/-- Translation of velocity frequency is free transport in physical position, with the exact
source normalization and sign convention. -/
theorem synth_coeffShear (a : MixedCoeffField d d) (t : ℝ)
    (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    synth (fun k eta => a k (eta + t • latticeToEuclidean k)) x v =
      synth a (fun i => x i - t * v i) v := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    (-(2 * Real.pi)⁻¹) • innerₗ E
  have hvel (k : LatticeVec d) :
      (∫ eta : E, a k (eta + t • latticeToEuclidean k) * velChar eta v) =
        velChar (-(t • latticeToEuclidean k)) v *
          ∫ eta : E, a k eta * velChar eta v := by
    have h := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume L (a k)
      (t • latticeToEuclidean k)
    have hform (c : E → ℂ) :
        VectorFourier.fourierIntegral Real.fourierChar volume L c v =
          ∫ eta : E, c eta * velChar eta v := by
      unfold VectorFourier.fourierIntegral
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun eta => by
        change (Real.fourierChar (-(L eta) v) : ℂ) * c eta =
          c eta * velChar eta v
        rw [Real.fourierChar_apply, velChar]
        dsimp [L]
        rw [mul_comm]
        congr 1
        congr 1
        push_cast
        field_simp [Real.pi_ne_zero]
    have hv := congrFun h v
    rw [hform, hform] at hv
    have hphase : (Real.fourierChar ((L (t • latticeToEuclidean k)) v) : ℂ) =
        velChar (-(t • latticeToEuclidean k)) v := by
      rw [Real.fourierChar_apply, velChar]
      congr 1
      dsimp [L]
      push_cast
      rw [inner_neg_left]
      field_simp [Real.pi_ne_zero]
      push_cast
      rfl
    change (∫ eta : E, a k (eta + t • latticeToEuclidean k) * velChar eta v) =
      (Real.fourierChar ((L (t • latticeToEuclidean k)) v) : ℂ) *
        ∫ eta : E, a k eta * velChar eta v at hv
    rw [hphase] at hv
    simpa [Function.comp_def] using hv
  unfold synth
  apply congrArg (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) * ·)
  apply tsum_congr
  intro k
  rw [hvel]
  have hchar : velChar (-(t • latticeToEuclidean k)) v * posChar k x =
      posChar k (fun i => x i - t * v i) := by
    rw [posChar, posChar, velChar, ← Complex.exp_add]
    congr 1
    simp only [PiLp.inner_apply, latticeToEuclidean_apply, inner_neg_left, inner_smul_left]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hi (i : Fin d) : inner ℝ (k i : ℝ) (v i) = (k i : ℝ) * v i := by
      exact (RCLike.inner_apply (k i : ℝ) (v i)).trans (by
        rw [starRingEnd_apply, star_trivial, mul_comm])
    simp_rw [hi]
    have hsum : (∑ i, (k i : ℝ) * (t * v i)) =
        t * ∑ i, (k i : ℝ) * v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    push_cast
    simp only [starRingEnd_apply, star_trivial]
    ring
  calc
    (velChar (-(t • latticeToEuclidean k)) v *
        (∫ eta : E, a k eta * velChar eta v)) * posChar k x =
        (∫ eta : E, a k eta * velChar eta v) *
          (velChar (-(t • latticeToEuclidean k)) v * posChar k x) := by ring
    _ = _ := by rw [hchar]

end

end LandauDamping.IndepMV
