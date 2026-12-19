import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction

/-! # Reality of conjugate-symmetric reconstructions -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-- Conjugate reflection of a velocity-frequency profile becomes conjugation of its synthesis. -/
theorem velocitySynthesis_star_eq_of_conj_neg
    (g h : EuclideanSpace ℝ (Fin d) → ℂ)
    (hg : ∀ eta, h (-eta) = (starRingEnd ℂ) (g eta))
    (v : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (velocitySynthesis g v) = velocitySynthesis h v := by
  have hnu : (starRingEnd ℂ) ((velocitySynthesisNormalization d : ℝ) : ℂ) =
      ((velocitySynthesisNormalization d : ℝ) : ℂ) := Complex.conj_ofReal _
  have hchar (eta : EuclideanSpace ℝ (Fin d)) :
      (starRingEnd ℂ) (velocityMode eta v) = velocityMode (-eta) v := by
    rw [velocityMode_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    rw [inner_neg_left]
    push_cast
    ring_nf
  rw [velocitySynthesis_def, velocitySynthesis_def, map_mul, hnu]
  congr 1
  have hreindex := (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp measurableEmbedding_neg
      (fun eta => h eta * velocityMode eta v)
  calc
    (starRingEnd ℂ) (∫ eta, g eta * velocityMode eta v) =
        ∫ eta, (starRingEnd ℂ) (g eta * velocityMode eta v) := integral_conj.symm
    _ = ∫ eta, h (-eta) * velocityMode (-eta) v := by
      apply integral_congr_ae
      filter_upwards with eta
      rw [map_mul, hchar, ← hg]
    _ = ∫ eta, h eta * velocityMode eta v := hreindex

/-- Conjugate symmetry in both Fourier variables makes the reconstructed profile real-valued. -/
theorem star_profileReconstruction_eq_self_of_conj_neg
    {a : MixedCoeffField d d}
    (hconj : ∀ k eta, a (-k) (-eta) = (starRingEnd ℂ) (a k eta))
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (profileReconstruction a z v) = profileReconstruction a z v := by
  have hmode (k : LatticeVec d) :
      (starRingEnd ℂ) (fourierMode k z) = fourierMode (-k) z := by
    rw [fourierMode_def, fourierMode_def, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    have hdot : mixedIntRealDot (-k) z = -mixedIntRealDot k z := by
      rw [mixedIntRealDot_def, mixedIntRealDot_def, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [hdot]
    push_cast
    ring_nf
  have hprofile (eta : EuclideanSpace ℝ (Fin d)) :
      latticeProfile a z (-eta) = (starRingEnd ℂ) (latticeProfile a z eta) := by
    rw [latticeProfile_def, latticeProfile_def]
    have hreindex := Equiv.tsum_eq (Equiv.neg (LatticeVec d))
      (fun k => (starRingEnd ℂ) (a k eta * fourierMode k z))
    calc
      (∑' k : LatticeVec d, a k (-eta) * fourierMode k z)
          = ∑' k : LatticeVec d,
              (starRingEnd ℂ) (a (-k) eta * fourierMode (-k) z) := by
            apply tsum_congr
            intro k
            rw [map_mul, hmode, ← hconj (-k) eta]
            simp
      _ = ∑' k : LatticeVec d, (starRingEnd ℂ) (a k eta * fourierMode k z) := hreindex
      _ = (starRingEnd ℂ) (∑' k : LatticeVec d, a k eta * fourierMode k z) :=
        (tsum_star (f := fun k : LatticeVec d => a k eta * fourierMode k z)).symm
  apply velocitySynthesis_star_eq_of_conj_neg
  exact hprofile

/-- Fixed points of the repository's conjugate reflection reconstruct to real values. -/
theorem star_profileReconstruction_eq_self_of_conjRefl
    {a : MixedCoeffField d d} (ha : conjRefl a = a)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    (starRingEnd ℂ) (profileReconstruction a z v) = profileReconstruction a z v := by
  apply star_profileReconstruction_eq_self_of_conj_neg
  intro k eta
  have h := congrFun (congrFun ha (-k)) (-eta)
  simpa only [conjRefl_apply, neg_neg] using h.symm

end

end LandauDamping.Limit
