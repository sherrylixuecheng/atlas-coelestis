import Coelestis.NuclearPhysics.BetheBlochHardRecoil
import Coelestis.NuclearPhysics.BetheBlochOrientationAverage

/-!
# NP-20 · Controlled overlap of finite-coordinate soft loss and free recoil

Use the same spatial recoil coordinate `Q = |q|²/(2m)` for both branches.
The hard branch uses the free-electron kinetic transfer
`T = √(m²+2mQ)−m`, its exact Born numerator, and the Jacobian
`dT/dQ`. The entire overlap band lies below the true two-body endpoint.
The longitudinal soft branch is the isotropic average of the exact
finite-coordinate plane-wave response. Every channel is open throughout
the band. Its dipole approximation integrates to the Rutherford
logarithm by the actual normalized Cartesian average and the TRK sums.

The difference between the two band integrals is bounded by the proven
finite-momentum longitudinal error plus the hard Born and change-of-recoil
error integrated over the band. The estimate concerns an explicitly
supplied band and the longitudinal branch. It does not establish a scale
separation for a given absorber, a free impulse limit for bound electrons,
or control spin or continuum corrections outside the model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Metric
open scoped BigOperators Interval RealInnerProductSpace

/-- The energy-weighted hard spectrum after transformation from electron
kinetic energy to spatial recoil. The physical two-body endpoint is enforced. -/
noncomputable def betheSpatialHardMomentDensity (prefactor M m E Q : ℝ) : ℝ :=
  let W := betheFreeRecoilMax M m E
  let T := Real.sqrt (m ^ 2 + 2 * m * Q) - m
  if Q ≤ W + W ^ 2 / (2 * m) then
    (T * betheExactHardTransfer prefactor M m E T) / (1 + T / m)
  else 0

/-- On a common recoil band the signed hard deviation from the Rutherford
first moment is nonnegative and has a linear band-width bound. -/
theorem bethe_spatial_hard_integral_rutherford_bound
    (prefactor M m E a b : ℝ)
    (hPrefactor : 0 ≤ prefactor) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E)
    (ha : 0 < a) (hab : a ≤ b)
    (hUpper : b ≤ betheFreeRecoilMax M m E + betheFreeRecoilMax M m E ^ 2 / (2 * m)) :
    let diff := prefactor / 2 * Real.log (b / a) -
      ∫ Q in a..b, betheSpatialHardMomentDensity prefactor M m E Q
    0 ≤ diff ∧ diff ≤
      prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)) * (b - a) := by
  intro diff
  let T := fun Q : ℝ => Real.sqrt (m ^ 2 + 2 * m * Q) - m
  let H := betheSpatialHardMomentDensity prefactor M m E
  let G := fun Q : ℝ => prefactor / 2 / Q
  let C := prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2))
  have hQpos (Q : ℝ) (hQ : Q ∈ Set.Icc a b) : 0 < Q := ha.trans_le hQ.1
  have hTpos (Q : ℝ) (hQ : Q ∈ Set.Icc a b) : 0 < T Q := by
    have := hQpos Q hQ
    exact sub_pos.mpr ((Real.lt_sqrt hm.le).mpr (by linarith [show 0 < 2 * m * Q by positivity]))
  have hHard (Q : ℝ) (hQ : Q ∈ Set.Icc a b) :
      H Q = (T Q * betheExactHardTransfer prefactor M m E (T Q)) / (1 + T Q / m) := by
    unfold H betheSpatialHardMomentDensity
    exact if_pos (hQ.2.trans hUpper)
  have hBound (Q : ℝ) (hQ : Q ∈ Set.Icc a b) : 0 ≤ G Q - H Q ∧ G Q - H Q ≤ C := by
    have hSquare : Real.sqrt (m ^ 2 + 2 * m * Q) ^ 2 = m ^ 2 + 2 * m * Q := by
      have := hQpos Q hQ
      exact Real.sq_sqrt (by positivity)
    have hRelation : T Q + T Q ^ 2 / (2 * m) = Q := by
      calc
        _ = (Real.sqrt (m ^ 2 + 2 * m * Q) ^ 2 - m ^ 2) / (2 * m) := by
          unfold T
          field_simp [hm.ne'] <;> ring
        _ = _ := by rw [hSquare]; field_simp [hm.ne'] <;> ring
    have h := bethe_spatial_recoil_hard_overlap_bound prefactor M m E (T Q)
      hPrefactor hM hm hEnergy (hTpos Q hQ)
    dsimp only at h
    rw [hRelation, ← hHard Q hQ] at h
    exact h
  have hGC : ContinuousOn G (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (fun Q hQ => (hQpos Q hQ).ne')
  have hHC : ContinuousOn H (Set.Icc a b) := by
    refine ContinuousOn.congr (f := fun Q =>
      (T Q * betheExactHardTransfer prefactor M m E (T Q)) / (1 + T Q / m)) ?_ hHard
    have hTC : Continuous T := by unfold T; fun_prop
    have hNum : Continuous (fun Q => prefactor / 2 *
        (1 - (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2) * T Q)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul hTC))
    have hDen : Continuous (fun Q => 1 + T Q / m) :=
      continuous_const.add (hTC.div_const m)
    exact (hTC.continuousOn.mul (hNum.continuousOn.div (hTC.pow 2).continuousOn
      (fun Q hQ => pow_ne_zero 2 (hTpos Q hQ).ne'))).div hDen.continuousOn
      (fun Q hQ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hTpos Q hQ).le hm.le)))
  have hIntG : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hIntH : IntervalIntegrable H volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hLog : (∫ Q in a..b, G Q) = prefactor / 2 * Real.log (b / a) := by
    unfold G
    calc
      _ = ∫ Q in a..b, prefactor / 2 * (1 / Q) := by
        apply intervalIntegral.integral_congr
        intro Q _
        exact (mul_one_div _ _).symm
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans_le hab)]
  have hDiff : diff = ∫ Q in a..b, G Q - H Q := by
    unfold diff
    rw [intervalIntegral.integral_sub hIntG hIntH, hLog]
  rw [hDiff]
  refine ⟨intervalIntegral.integral_nonneg hab (fun Q hQ => (hBound Q hQ).1), ?_⟩
  have hIntC : IntervalIntegrable (fun _ : ℝ => C) volume a b :=
    continuous_const.intervalIntegrable a b
  have hUpperIntegral := intervalIntegral.integral_mono_on hab (hIntG.sub hIntH)
    hIntC (fun Q hQ => (hBound Q hQ).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using hUpperIntegral

private theorem bethe_isotropic_dipole_band_eq_rutherford {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (g : ι)
    (prefactor m ħ a b : ℝ) (hm : 0 < m) (hPlanck : 0 < ħ) (ha : 0 < a) (hab : a ≤ b)
    (hGround : ∀ n, n ≠ g → e g < e n)
    (hCartesian : ∀ j : Fin 3, ∑ n : {n : ι // n ≠ g},
      Coelestis.Spectroscopy.oscillatorStrength m ħ e
        (∑ k, betheCoordinatePosition basis (fun r => x k r j)) g n = (Fintype.card κ : ℝ)) :
    let energy := fun n : {n : ι // n ≠ g} => e n - e g
    betheSphereMean (fun u => betheBornSoftLoss prefactor b energy (fun _ => a)
      (fun n Q => betheDipoleFormSq m ħ (Fintype.card κ)
        ((∑ k, betheCoordinatePosition basis (fun r => betheProjectedPosition u (x k r))) n g) Q)) =
      prefactor / 2 * Real.log (b / a) := by
  intro energy
  let D := fun u : BetheDirection => ∑ k,
    betheCoordinatePosition basis (fun r => betheProjectedPosition u (x k r))
  let f := fun (u : BetheDirection) (n : {n : ι // n ≠ g}) =>
    Coelestis.Spectroscopy.oscillatorStrength m ħ e (D u) g n
  let w := fun u n => f u n / (Fintype.card κ : ℝ)
  let L := prefactor / 2 * Real.log (b / a)
  have hBand (u : BetheDirection) :
      betheBornSoftLoss prefactor b energy (fun _ => a)
        (fun n Q => betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q) =
        L * ∑ n, w u n := by
    unfold betheBornSoftLoss
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hGap : 0 < energy n := sub_pos.mpr (hGround n n.2)
    have hIntegrand : (∫ Q in a..b,
        prefactor / 2 * betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q / Q ^ 2) =
        ∫ Q in a..b, (prefactor / 2 * w u n / energy n) * (1 / Q) := by
      apply intervalIntegral.integral_congr
      intro Q hQ
      rw [Set.uIcc_of_le hab] at hQ
      have hQpos := ha.trans_le hQ.1
      change prefactor / 2 * betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q / Q ^ 2 = _
      rw [bethe_dipole_form_sq_eq_oscillator_strength m ħ (Fintype.card κ) e (D u) g n Q
        hm.le hPlanck.ne' Fintype.card_ne_zero hQpos.le (hGround n n.2).ne']
      change prefactor / 2 * (w u n * Q / energy n) / Q ^ 2 = _
      field_simp [hQpos.ne', hGap.ne'] <;> ring
    rw [hIntegrand, intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans_le hab)]
    unfold L
    field_simp [hGap.ne'] <;> ring
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hCont (n : {n : ι // n ≠ g}) : Continuous (fun u => w u n) := by
    have hD : Continuous (fun u => D u n g) := by
      simp only [D, Matrix.sum_apply, betheCoordinatePosition]
      apply continuous_finsetSum _
      intro k _
      apply continuous_finsetSum _
      intro r _
      apply continuous_const.mul
      apply Complex.continuous_ofReal.comp
      unfold betheProjectedPosition
      exact continuous_subtypeVal.inner continuous_const
    unfold w f Coelestis.Spectroscopy.oscillatorStrength
    exact ((Complex.continuous_normSq.comp hD).const_mul _).div_const _
  have hInt (n : {n : ι // n ≠ g}) : Integrable (fun u => w u n) μ :=
    (hCont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMeanW (n : {n : ι // n ≠ g}) :
      betheSphereMean (fun u => w u n) = betheSphereMean (fun u => f u n) / (Fintype.card κ : ℝ) := by
    simp only [betheSphereMean, w, integral_div]
    ring
  have hS := bethe_orientation_averaged_weights_sum basis x e g m ħ hCartesian
  change (∑ n, betheSphereMean (fun u => f u n) / (Fintype.card κ : ℝ)) = 1 at hS
  have hNorm : betheSphereMean (fun u => ∑ n, w u n) = 1 := by
    have hEq : betheSphereMean (fun u => ∑ n, w u n) =
        ∑ n, betheSphereMean (fun u => w u n) := by
      unfold betheSphereMean
      change (∫ u, ∑ n, w u n ∂μ) / (4 * Real.pi) = _
      rw [integral_finsetSum Finset.univ (fun n _ => hInt n), Finset.sum_div]
    rw [hEq]
    simp_rw [hMeanW]
    exact hS
  change betheSphereMean (fun u => betheBornSoftLoss prefactor b energy (fun _ => a)
    (fun n Q => betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q)) = L
  simp_rw [hBand]
  calc
    _ = L * betheSphereMean (fun u => ∑ n, w u n) := by
      rw [betheSphereMean, betheSphereMean, integral_const_mul, mul_div_assoc]
    _ = _ := by rw [hNorm, mul_one]

/-- Quantitative longitudinal soft–hard comparison in a finite-coordinate target
on the same spatial recoil band, without a hypothesis of matching. -/
theorem bethe_longitudinal_soft_hard_overlap_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (g : ι)
    (prefactor M m E ħ a b : ℝ)
    (hPrefactor : 0 ≤ prefactor) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E)
    (hPlanck : 0 < ħ) (ha : 0 < a) (hab : a ≤ b)
    (hUpper : b ≤ betheFreeRecoilMax M m E + betheFreeRecoilMax M m E ^ 2 / (2 * m))
    (hGround : ∀ n, n ≠ g → e g < e n)
    (hOpen : ∀ n, n ≠ g → (e n - e g) ^ 2 / (2 * m * ((E ^ 2 - M ^ 2) / E ^ 2)) ≤ a)
    (hOrth : ∀ n : {n : ι // n ≠ g}, ∑ r, star (basis r n) * basis r g = 0)
    (hCartesian : ∀ j : Fin 3, ∑ n : {n : ι // n ≠ g},
      Coelestis.Spectroscopy.oscillatorStrength m ħ e
        (∑ k, betheCoordinatePosition basis (fun r => x k r j)) g n = (Fintype.card κ : ℝ)) :
    let energy := fun n : {n : ι // n ≠ g} => e n - e g
    let position := fun (u : BetheDirection) k r => betheProjectedPosition u (x k r)
    let exactSoft := betheSphereMean (fun u => betheBornSoftLoss prefactor b energy (fun _ => a)
      (fun n Q => Complex.normSq
        (betheCoordinateDensity basis (position u) n g (Real.sqrt (2 * m * Q) / ħ)) /
          (Fintype.card κ : ℝ)))
    |exactSoft - (∫ Q in a..b, betheSpatialHardMomentDensity prefactor M m E Q)| ≤
      (∑ n, energy n *
        (prefactor * (Real.sqrt (2 * m) / ħ) ^ 3 *
          betheRadialTransitionMoment basis x n g 1 * betheRadialTransitionMoment basis x n g 2 /
          (Fintype.card κ : ℝ) * (2 * (Real.sqrt b - Real.sqrt a)))) +
      prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)) * (b - a) := by
  intro energy position exactSoft
  let hard := ∫ Q in a..b, betheSpatialHardMomentDensity prefactor M m E Q
  let rutherford := prefactor / 2 * Real.log (b / a)
  have hSoft := bethe_orientation_averaged_soft_loss_bound basis x g energy (fun _ => a)
    prefactor m ħ b hOrth (fun n => (sub_pos.mpr (hGround n n.2)).le)
    (fun _ => ha) (fun _ => hab) hm hPlanck hPrefactor
  have hDipole := bethe_isotropic_dipole_band_eq_rutherford basis x e g prefactor m ħ a b
    hm hPlanck ha hab hGround hCartesian
  dsimp only at hSoft hDipole
  change |exactSoft - _| ≤ _ at hSoft
  rw [hDipole] at hSoft
  have hHard := bethe_spatial_hard_integral_rutherford_bound prefactor M m E a b
    hPrefactor hM hm hEnergy ha hab hUpper
  change 0 ≤ rutherford - hard ∧ _ at hHard
  change |exactSoft - hard| ≤ _
  rw [show exactSoft - hard = (exactSoft - rutherford) + (rutherford - hard) by ring]
  exact (abs_add_le _ _).trans (add_le_add hSoft (by
    rw [abs_of_nonneg hHard.1]
    exact hHard.2))

end Coelestis.NuclearPhysics
