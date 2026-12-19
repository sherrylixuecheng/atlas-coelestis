import LandauDamping.Physical.ReconstructionInjective
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding
import LandauDamping.Limit.ScatteringCurrent

/-!
# Velocity moments of a finite-order reconstruction

The finite-coordinate Fourier multiplier identifies multiplication by a velocity monomial after
inverse synthesis with the signed member of a coefficient moment family.  The hypotheses are
finite-order: `S3RegX q` and naming only through degree `q`.
-/

namespace LandauDamping

namespace IndepMV

/-- The coefficient field of the physical `alpha`-moment.  The sign converts the stored
frequency-derivative convention to multiplication by the physical velocity monomial. -/
noncomputable def physicalMomentCoeff {d : ℕ}
    (A : (Fin d → ℕ) → FieldTrace.MixedCoeffField d d) (alpha : Fin d → ℕ) :
    FieldTrace.MixedCoeffField d d :=
  fun k eta => (-1 : ℂ) ^ (∑ i, alpha i) * A alpha k eta

end IndepMV

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {d q : ℕ}

theorem velocitySynthesis_moment_of_S3RegX
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d q) a)
    (hreg : ∀ k : LatticeVec d,
      S3RegX q (fun z : X d => a 0 k (xToEuclidean z)))
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d q)
    (k : LatticeVec d) (v : EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial alpha v * velocitySynthesis (a 0 k) v =
      (-1 : ℂ) ^ (∑ i, alpha i) * velocitySynthesis (a alpha k) v := by
  classical
  let n := ∑ i, alpha i
  let w : EuclideanSpace ℝ (Fin d) := -(((2 * Real.pi)⁻¹ : ℝ) • v)
  have hdeg : n ≤ q := mem_multiIndexLeDeg.mp halpha
  have hderiv : FieldTrace.iteratedCoordDerivE alpha (a 0 k) =
      fun eta => Complex.I ^ n * a alpha k eta := by
    funext eta
    have hname := congrFun (hvel alpha halpha k) (euclideanToX eta)
    have hbridge := congrFun
      (FieldTrace.iteratedCoordDerivX_eq_E alpha (hreg k).1 (by omega))
      (euclideanToX eta)
    rw [xToEuclidean_euclideanToX] at hname hbridge
    exact hbridge.symm.trans hname
  have hregE : FieldTrace.S3RegE q (a 0 k) := by
    simpa only [xToEuclidean_euclideanToX] using
      (FieldTrace.S3RegE_of_S3RegX q (hreg k))
  have hfourier := FieldTrace.fourier_iteratedCoordDerivE q hregE alpha hdeg w
  rw [hderiv] at hfourier
  have hconst : FourierTransform.fourier (fun eta => Complex.I ^ n * a alpha k eta) w =
      Complex.I ^ n * FourierTransform.fourier (a alpha k) w := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have heq : (fun eta : EuclideanSpace ℝ (Fin d) =>
        Real.fourierChar (- ⟪eta, w⟫) • (Complex.I ^ n * a alpha k eta)) =
        fun eta => Complex.I ^ n *
          (((Real.fourierChar (- ⟪eta, w⟫) : Circle) : ℂ) * a alpha k eta) := by
      funext eta
      change ((Real.fourierChar (- ⟪eta, w⟫) : Circle) : ℂ) *
          (Complex.I ^ n * a alpha k eta) =
        Complex.I ^ n *
          (((Real.fourierChar (- ⟪eta, w⟫) : Circle) : ℂ) * a alpha k eta)
      ring
    rw [heq]
    change (∫ eta, (Complex.I ^ n) •
        (((Real.fourierChar (- ⟪eta, w⟫) : Circle) : ℂ) * a alpha k eta)) =
      (Complex.I ^ n) • ∫ eta,
        (((Real.fourierChar (- ⟪eta, w⟫) : Circle) : ℂ) * a alpha k eta)
    exact MeasureTheory.integral_smul _ _
  rw [hconst] at hfourier
  have hsymbol : (∏ j, ((2 * Real.pi * Complex.I) * ((w j : ℝ) : ℂ)) ^ alpha j) =
      (-Complex.I) ^ n * (CylinderFourier.velMonomial alpha v : ℂ) := by
    unfold w n CylinderFourier.velMonomial
    simp only [PiLp.neg_apply, PiLp.smul_apply]
    have hterm : ∀ j : Fin d,
        (2 * (Real.pi : ℂ) * Complex.I *
            ((-(((2 * Real.pi)⁻¹ : ℝ) • (v j : ℝ)) : ℝ) : ℂ)) ^ alpha j =
          ((-Complex.I) * ((v j : ℝ) : ℂ)) ^ alpha j := by
      intro j
      congr 1
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hc : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (by exact_mod_cast hpi)
      simp only [smul_eq_mul]
      push_cast
      calc
        2 * (Real.pi : ℂ) * Complex.I *
            (-((2 * (Real.pi : ℂ))⁻¹ * (v j : ℂ)))
          = -(Complex.I * ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) * (v j : ℂ)) := by ring
        _ = -Complex.I * (v j : ℂ) := by rw [hc]; ring
    have hprod : (∏ j, (2 * (Real.pi : ℂ) * Complex.I *
          ((-(((2 * Real.pi)⁻¹ : ℝ) • (v j : ℝ)) : ℝ) : ℂ)) ^ alpha j) =
        ∏ j, ((-Complex.I) * ((v j : ℝ) : ℂ)) ^ alpha j := by
      apply Finset.prod_congr rfl
      intro j _
      exact hterm j
    rw [hprod]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [hsymbol] at hfourier
  rw [velocitySynthesis_eq_fourier, velocitySynthesis_eq_fourier]
  change (CylinderFourier.velMonomial alpha v : ℂ) *
      ((velocitySynthesisNormalization d : ℂ) * FourierTransform.fourier (a 0 k) w) =
    (-1 : ℂ) ^ n * ((velocitySynthesisNormalization d : ℂ) *
      FourierTransform.fourier (a alpha k) w)
  have hI : Complex.I ^ n * FourierTransform.fourier (a alpha k) w =
      (-Complex.I) ^ n * (CylinderFourier.velMonomial alpha v : ℂ) *
        FourierTransform.fourier (a 0 k) w :=
    hfourier
  have hInonzero : Complex.I ^ n ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hnegI : (-Complex.I) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [neg_pow]
  rw [hnegI] at hI
  have hbase : FourierTransform.fourier (a alpha k) w =
      (-1 : ℂ) ^ n * (CylinderFourier.velMonomial alpha v : ℂ) *
        FourierTransform.fourier (a 0 k) w := by
    apply (mul_left_cancel₀ hInonzero)
    rw [hI]
    ring
  rw [hbase]
  have hsign : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; simp
  calc
    (CylinderFourier.velMonomial alpha v : ℂ) *
        ((velocitySynthesisNormalization d : ℂ) * FourierTransform.fourier (a 0 k) w)
      = ((-1 : ℂ) ^ n) ^ 2 *
          ((CylinderFourier.velMonomial alpha v : ℂ) *
            ((velocitySynthesisNormalization d : ℂ) * FourierTransform.fourier (a 0 k) w)) := by
              rw [hsign, one_mul]
    _ = (-1 : ℂ) ^ n * ((velocitySynthesisNormalization d : ℂ) *
          ((-1 : ℂ) ^ n * (CylinderFourier.velMonomial alpha v : ℂ) *
            FourierTransform.fourier (a 0 k) w)) := by ring

theorem profileReconstruction_moment_of_S3RegX
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d q) a)
    (hreg : ∀ k : LatticeVec d,
      S3RegX q (fun z : X d => a 0 k (xToEuclidean z)))
    {C0 Ca lam s : ℝ}
    (hdec0 : HasMixedGevreyDecay (a 0) C0 lam s)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d q)
    (hdeca : HasMixedGevreyDecay (a alpha) Ca lam s)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial alpha v * profileReconstruction (a 0) x v =
      profileReconstruction (IndepMV.physicalMomentCoeff (d := d) a alpha) x v := by
  have hdecs : HasMixedGevreyDecay
      (IndepMV.physicalMomentCoeff (d := d) a alpha) Ca lam s := by
    constructor
    · exact hdeca.lam_pos
    · exact hdeca.s_pos
    · intro k
      exact continuous_const.mul (hdeca.fiber_cont k)
    · intro k eta
      rw [IndepMV.physicalMomentCoeff, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      exact hdeca.norm_le k eta
  rw [hdec0.profileReconstruction_eq_tsum x v,
    hdecs.profileReconstruction_eq_tsum x v, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← mul_assoc, velocitySynthesis_moment_of_S3RegX hvel hreg halpha k v]
  change ((-1 : ℂ) ^ (∑ i, alpha i) * velocitySynthesis (a alpha k) v) *
      PeriodicSynthesis.fourierMode k x =
    velocitySynthesis (fun eta => (-1 : ℂ) ^ (∑ i, alpha i) * a alpha k eta) v *
      PeriodicSynthesis.fourierMode k x
  rw [velocitySynthesis_const_mul]

end

end Limit

end LandauDamping
