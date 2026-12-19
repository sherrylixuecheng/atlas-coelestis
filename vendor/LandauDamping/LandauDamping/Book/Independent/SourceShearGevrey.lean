import LandauDamping.Book.Independent.SourceSynthesisShear
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Decay

/-! # Uniform Gevrey control under source shears -/

namespace LandauDamping.IndepMV

open CylinderFourier PeriodicBox

noncomputable section

variable {d : ℕ}

/-- The unsheared bracket costs at most `2 + |t|` times the sheared bracket. -/
theorem mixedBracket_le_shear_factor (t : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ≤ (2 + |t|) *
      mixedBracket k (eta + t • latticeToEuclidean k) := by
  let z := eta + t • latticeToEuclidean k
  have hadd := mixedBracket_add_le (d := d) (n := d) k 0 z
    (-(t • latticeToEuclidean k))
  have heta : z + -(t • latticeToEuclidean k) = eta := by
    dsimp [z]
    abel
  have hk : k + 0 = k := add_zero k
  rw [hk, heta] at hadd
  have haux : mixedBracket (0 : LatticeVec d) (-(t • latticeToEuclidean k)) ≤
      (1 + |t|) * mixedBracket k z := by
    have hA0 : 0 ≤ mixedBracket (0 : LatticeVec d)
        (-(t • latticeToEuclidean k)) := mixedBracket_nonneg _ _
    have hB0 : 0 ≤ (1 + |t|) * mixedBracket k z :=
      mul_nonneg (by positivity) (mixedBracket_nonneg _ _)
    have hkB := latticeNorm_le_mixedBracket k z
    have h1B := one_le_mixedBracket k z
    have hsquare : mixedBracket (0 : LatticeVec d)
          (-(t • latticeToEuclidean k)) ^ 2 ≤
        ((1 + |t|) * mixedBracket k z) ^ 2 := by
      rw [mixedBracket_sq, latticeNorm_zero, zero_pow (by omega), add_zero,
        norm_neg, norm_smul, Real.norm_eq_abs]
      change 1 + (|t| * latticeNorm k) ^ 2 ≤ _
      have hmul := mul_le_mul_of_nonneg_left hkB (abs_nonneg t)
      have hmul2 : (|t| * latticeNorm k) ^ 2 ≤
          (|t| * mixedBracket k z) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) (latticeNorm_nonneg k)) hmul 2
      have hcross : 0 ≤ |t| * mixedBracket k z ^ 2 :=
        mul_nonneg (abs_nonneg t) (sq_nonneg _)
      nlinarith [sq_nonneg (mixedBracket k z), sq_nonneg (|t| * latticeNorm k),
        sq_nonneg (|t| * mixedBracket k z)]
    nlinarith
  calc
    mixedBracket k eta ≤ mixedBracket k z +
        mixedBracket (0 : LatticeVec d) (-(t • latticeToEuclidean k)) := hadd
    _ ≤ mixedBracket k z + (1 + |t|) * mixedBracket k z := add_le_add_right haux _
    _ = (2 + |t|) * mixedBracket k z := by ring

/-- On a finite horizon, a fixed fraction of the original sheared Gevrey exponent is controlled
by the exponent at the shifted frequency. -/
theorem gevreyExponent_le_shifted_of_abs_le {lam s t T : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (ht : |t| ≤ T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (lam / (2 + T) ^ s) * mixedBracket k eta ^ s ≤
      lam * mixedBracket k (eta + t • latticeToEuclidean k) ^ s := by
  have hT : 0 ≤ T := le_trans (abs_nonneg t) ht
  have hfac : (2 + |t|) ≤ 2 + T := by linarith
  have hb := mixedBracket_le_shear_factor t k eta
  have hpow := Real.rpow_le_rpow (mixedBracket_nonneg _ _) hb hs
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 + |t|) (mixedBracket_nonneg _ _)] at hpow
  have hden : 0 < (2 + T) ^ s := Real.rpow_pos_of_pos (by linarith) _
  have hratio : (2 + |t|) ^ s / (2 + T) ^ s ≤ 1 := by
    rw [div_le_one hden]
    exact Real.rpow_le_rpow (by positivity) hfac hs
  calc
    (lam / (2 + T) ^ s) * mixedBracket k eta ^ s
        ≤ (lam / (2 + T) ^ s) *
          ((2 + |t|) ^ s * mixedBracket k (eta + t • latticeToEuclidean k) ^ s) := by
            gcongr
    _ = lam * ((2 + |t|) ^ s / (2 + T) ^ s) *
        mixedBracket k (eta + t • latticeToEuclidean k) ^ s := by ring
    _ ≤ lam * 1 * mixedBracket k (eta + t • latticeToEuclidean k) ^ s := by
      gcongr
      exact Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    _ = _ := by ring

/-- A common positive Gevrey radius survives every coefficient shear on a finite horizon. -/
theorem Limit.HasMixedGevreyDecay.coeffShear_of_abs_le
    {a : FieldTrace.MixedCoeffField d d} {C lam s t T : ℝ}
    (h : Limit.HasMixedGevreyDecay a C lam s) (ht : |t| ≤ T) :
    Limit.HasMixedGevreyDecay
      (fun k eta => a k (eta + t • latticeToEuclidean k))
      C (lam / (2 + T) ^ s) s := by
  have hT : 0 ≤ T := le_trans (abs_nonneg t) ht
  refine
    { lam_pos := div_pos h.lam_pos (Real.rpow_pos_of_pos (by linarith) _)
      s_pos := h.s_pos
      fiber_cont := fun k => (h.fiber_cont k).comp
        (continuous_id.add continuous_const)
      norm_le := ?_ }
  intro k eta
  refine (h.norm_le k (eta + t • latticeToEuclidean k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ h.const_nonneg
  apply Real.exp_le_exp.mpr
  have hexp := gevreyExponent_le_shifted_of_abs_le h.lam_pos.le h.s_pos.le ht k eta
  linarith

end

end LandauDamping.IndepMV
