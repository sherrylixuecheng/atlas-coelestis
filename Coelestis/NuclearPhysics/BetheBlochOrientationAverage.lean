import Coelestis.NuclearPhysics.BetheBlochFiniteMomentum
import Coelestis.Elasticity.KelvinSurfaceMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# NP-20 · Isotropic target orientations in the finite-momentum Born model

At a fixed recoil magnitude the transfer direction in the target frame is averaged over
the Euclidean unit sphere with probability element `dΩ/(4π)`. This models isotropically
oriented targets with orientation-independent excitation energies and recoil endpoints.
For a fixed target the kinematically accessible directions at a given energy and recoil
are constrained by the projectile velocity. The sphere here averages target orientations.

Project each Cartesian electron position on the direction, apply the finite-momentum
estimate, and bound the projected moments by the absolute radial moments. The same bound
survives orientation averaging. The actual surface second moments give the arithmetic mean
of the three Cartesian oscillator strengths, including complex transition amplitudes. If
each Cartesian sum has its TRK value, the isotropic per-electron sum is one. The microscopic
transverse current, hard-kernel accuracy and continuum response remain outside this model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Metric
open scoped BigOperators Interval RealInnerProductSpace

noncomputable abbrev BetheDirection := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The normalized Euclidean surface average over target-frame directions. -/
noncomputable def betheSphereMean (f : BetheDirection → ℝ) : ℝ :=
  (∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) / (4 * Real.pi)

/-- Projection of an electron coordinate onto a target-frame direction. -/
noncomputable def betheProjectedPosition (u : BetheDirection) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪u.val, x⟫

/-- Orientation-independent absolute moments of the coordinate-basis transition. -/
noncomputable def betheRadialTransitionMoment {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (n g : ι) (p : ℕ) : ℝ :=
  ∑ k, ∑ a, ‖star (basis a n) * basis a g‖ * ‖x k a‖ ^ p

local notation "ω₂" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))

private theorem bethe_sphere_area : Measure.real ω₂ Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)] <;> ring

private theorem bethe_direction_coord_continuous (j : Fin 3) :
    Continuous (fun u : BetheDirection => u.val j) :=
  (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp continuous_subtypeVal

private theorem bethe_sphere_mean_sub_le (f h : BetheDirection → ℝ)
    (hf : Continuous f) (hh : Continuous h) (C : ℝ) (hBound : ∀ u, |f u - h u| ≤ C) :
    |betheSphereMean f - betheSphereMean h| ≤ C := by
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hfi : Integrable f ω₂ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hhi : Integrable h ω₂ :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have hNorm : ‖∫ u, f u - h u ∂ω₂‖ ≤ C * (4 * Real.pi) := by
    rw [← bethe_sphere_area]
    exact norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hBound u)
  have hArea : 0 < 4 * Real.pi := by positivity
  rw [betheSphereMean, betheSphereMean, ← sub_div, ← integral_sub hfi hhi,
    abs_div, abs_of_pos hArea, div_le_iff₀ hArea, ← Real.norm_eq_abs]
  exact hNorm

private theorem bethe_projected_moment_le_radial {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (u : BetheDirection)
    (n g : ι) (p : ℕ) :
    betheCoordinateMoment basis (fun k a => betheProjectedPosition u (x k a)) n g p ≤
      betheRadialTransitionMoment basis x n g p := by
  have hUnit : ‖u.val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using u.property
  unfold betheCoordinateMoment betheRadialTransitionMoment
  refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun a _ => ?_))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold betheProjectedPosition
  simpa only [hUnit, one_mul] using abs_real_inner_le_norm u.val (x k a)

private theorem bethe_born_soft_loss_continuous {ι : Type*} [Fintype ι]
    (form : BetheDirection → ι → ℝ → ℝ) (energy qMin : ι → ℝ) (prefactor cutoff : ℝ)
    (hMin : ∀ i, 0 < qMin i) (hRange : ∀ i, qMin i ≤ cutoff)
    (hCont : ∀ i, Continuous (fun p : BetheDirection × ℝ => form p.1 i p.2)) :
    Continuous (fun u => betheBornSoftLoss prefactor cutoff energy qMin (form u)) := by
  unfold betheBornSoftLoss
  apply continuous_finsetSum _
  intro i _
  apply Continuous.const_mul
  let kernel := fun u Q => prefactor / 2 * form u i Q / (max Q (qMin i)) ^ 2
  have hk : Continuous (Function.uncurry kernel) := by
    exact (continuous_const.mul (hCont i)).div ((continuous_snd.max continuous_const).pow 2)
      (fun p => pow_ne_zero 2 ((hMin i).trans_le (le_max_right p.2 (qMin i))).ne')
  have hEq (u : BetheDirection) :
      (∫ Q in qMin i..cutoff, prefactor / 2 * form u i Q / Q ^ 2) =
        ∫ Q in qMin i..cutoff, kernel u Q := by
    apply intervalIntegral.integral_congr
    intro Q hQ
    rw [Set.uIcc_of_le (hRange i)] at hQ
    simp only [kernel, max_eq_left hQ.1]
  simp_rw [hEq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hk _ _

/-- The longitudinal loss estimate survives normalized orientation averaging with the same
recoil endpoints and with radial moments in place of their directional counterparts. -/
theorem bethe_orientation_averaged_soft_loss_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (g : ι)
    (energy qMin : {n : ι // n ≠ g} → ℝ) (prefactor mass ħ cutoff : ℝ)
    (hOrth : ∀ n : {n : ι // n ≠ g}, ∑ a, star (basis a n) * basis a g = 0)
    (hEnergy : ∀ n, 0 ≤ energy n) (hMin : ∀ n, 0 < qMin n) (hRange : ∀ n, qMin n ≤ cutoff)
    (hMass : 0 < mass) (hPlanck : 0 < ħ) (hPrefactor : 0 ≤ prefactor) :
    let position := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
    let exactLoss := fun u => betheBornSoftLoss prefactor cutoff energy qMin
      (fun n Q => Complex.normSq
        (betheCoordinateDensity basis (position u) n g (Real.sqrt (2 * mass * Q) / ħ)) /
        (Fintype.card κ : ℝ))
    let dipoleLoss := fun u => betheBornSoftLoss prefactor cutoff energy qMin
      (fun n Q => betheDipoleFormSq mass ħ (Fintype.card κ)
        ((∑ k, betheCoordinatePosition basis (position u k)) n g) Q)
    |betheSphereMean exactLoss - betheSphereMean dipoleLoss| ≤
      ∑ n, energy n *
        (prefactor * (Real.sqrt (2 * mass) / ħ) ^ 3 *
          betheRadialTransitionMoment basis x n g 1 * betheRadialTransitionMoment basis x n g 2 /
          (Fintype.card κ : ℝ) * (2 * (Real.sqrt cutoff - Real.sqrt (qMin n)))) := by
  intro position exactLoss dipoleLoss
  have hPosition (k : κ) (a : σ) : Continuous (fun p : BetheDirection × ℝ => position p.1 k a) :=
    (continuous_subtypeVal.comp continuous_fst).inner continuous_const
  have hWave : Continuous (fun p : BetheDirection × ℝ => Real.sqrt (2 * mass * p.2) / ħ) :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd)).div_const ħ
  have hExact : Continuous exactLoss := by
    unfold exactLoss
    apply bethe_born_soft_loss_continuous _ energy qMin prefactor cutoff hMin hRange
    intro n
    apply Continuous.div_const
    apply Complex.continuous_normSq.comp
    unfold betheCoordinateDensity
    apply continuous_finsetSum _
    intro k _
    apply continuous_finsetSum _
    intro a _
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (hWave.mul (hPosition k a)))))
  have hDipole : Continuous dipoleLoss := by
    unfold dipoleLoss
    apply bethe_born_soft_loss_continuous _ energy qMin prefactor cutoff hMin hRange
    intro n
    unfold betheDipoleFormSq
    apply Continuous.div_const
    apply Complex.continuous_normSq.comp
    apply Continuous.mul
    · fun_prop
    · simp only [Matrix.sum_apply, betheCoordinatePosition]
      apply continuous_finsetSum _
      intro k _
      apply continuous_finsetSum _
      intro a _
      exact continuous_const.mul (Complex.continuous_ofReal.comp (hPosition k a))
  apply bethe_sphere_mean_sub_le exactLoss dipoleLoss hExact hDipole
  intro u
  refine (bethe_coordinate_soft_loss_sub_dipole_bound basis (position u) g energy qMin
    prefactor mass ħ cutoff hOrth hEnergy hMin hRange hMass hPlanck hPrefactor).trans ?_
  apply Finset.sum_le_sum
  intro n _
  have hWidth : 0 ≤ Real.sqrt cutoff - Real.sqrt (qMin n) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (hRange n))
  have hProjected (p : ℕ) : 0 ≤ betheCoordinateMoment basis (position u) n g p := by
    unfold betheCoordinateMoment
    positivity
  have hMoment (p : ℕ) :=
    bethe_projected_moment_le_radial basis x u n g p
  have hRadial (p : ℕ) : 0 ≤ betheRadialTransitionMoment basis x n g p :=
    (hProjected p).trans (hMoment p)
  have hProduct :
      betheCoordinateMoment basis (position u) n g 1 *
          betheCoordinateMoment basis (position u) n g 2 ≤
        betheRadialTransitionMoment basis x n g 1 *
          betheRadialTransitionMoment basis x n g 2 :=
    mul_le_mul (hMoment 1) (hMoment 2) (hProjected 2) (hRadial 1)
  have hFactor : 0 ≤ energy n *
      (prefactor * (Real.sqrt (2 * mass) / ħ) ^ 3 / (Fintype.card κ : ℝ) *
        (2 * (Real.sqrt cutoff - Real.sqrt (qMin n)))) := by
    have := hEnergy n
    positivity
  convert mul_le_mul_of_nonneg_left hProduct hFactor using 1 <;> ring

private theorem bethe_sphere_integral_real_dipole_sq (d : Fin 3 → ℝ) :
    (∫ u : BetheDirection, (∑ j, u.val j * d j) ^ 2 ∂ω₂) =
      (4 * Real.pi / 3) * ∑ j, d j ^ 2 := by
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let term (i j : Fin 3) (u : BetheDirection) := (d i * d j) * (u.val i * u.val j)
  have hTerm (i j : Fin 3) : Integrable (term i j) ω₂ := by
    have hc : Continuous (term i j) :=
      ((bethe_direction_coord_continuous i).mul (bethe_direction_coord_continuous j)).const_mul _
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hExpand (u : BetheDirection) :
      (∑ j, u.val j * d j) ^ 2 = ∑ i, ∑ j, term i j u := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold term
    ring
  simp_rw [hExpand]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hTerm i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hTerm _ j)]
  simp only [term, integral_const_mul, Coelestis.Elasticity.kelvin_surface_second_moment,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem bethe_sphere_integral_complex_dipole_sq (d : Fin 3 → ℂ) :
    (∫ u : BetheDirection, Complex.normSq (∑ j, (u.val j : ℂ) * d j) ∂ω₂) =
      (4 * Real.pi / 3) * ∑ j, Complex.normSq (d j) := by
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hInt (c : Fin 3 → ℝ) :
      Integrable (fun u : BetheDirection => (∑ j, u.val j * c j) ^ 2) ω₂ := by
    have hLin : Continuous (fun u : BetheDirection => ∑ j, u.val j * c j) :=
      continuous_finsetSum Finset.univ (fun j _ =>
        (bethe_direction_coord_continuous j).mul continuous_const)
    have hc := hLin.pow 2
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← pow_two]
  rw [integral_add (hInt (fun j => (d j).re)) (hInt (fun j => (d j).im))]
  rw [bethe_sphere_integral_real_dipole_sq, bethe_sphere_integral_real_dipole_sq,
    Finset.sum_add_distrib]
  ring

private theorem bethe_projected_position_matrix_element {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (u : BetheDirection) (n g : ι) :
    (∑ k, betheCoordinatePosition basis (fun a => betheProjectedPosition u (x k a))) n g =
      ∑ j : Fin 3, (u.val j : ℂ) * (∑ k, betheCoordinatePosition basis (fun a => x k a j)) n g := by
  simp only [Matrix.sum_apply, betheCoordinatePosition, betheProjectedPosition, PiLp.inner_apply,
    Real.inner_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  calc
    _ = ∑ k, ∑ j : Fin 3, ∑ a, star (basis a n) * basis a g *
          ((u.val j : ℂ) * (x k a j : ℂ)) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j : Fin 3, ∑ k, ∑ a, star (basis a n) * basis a g *
          ((u.val j : ℂ) * (x k a j : ℂ)) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ => ?_)))
      ring

/-- For the actual Euclidean surface measure, the directional oscillator strength is
averaged by taking one third of the sum of the three Cartesian strengths. -/
theorem bethe_orientation_averaged_oscillator_strength {ι κ σ : Type*}
    [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ)
    (g n : ι) (mass ħ : ℝ) :
    betheSphereMean (fun u =>
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => betheProjectedPosition u (x k a))) g n) =
      (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 := by
  let D : Fin 3 → Matrix ι ι ℂ := fun j => ∑ k, betheCoordinatePosition basis (fun a => x k a j)
  let C := 2 * mass / ħ ^ 2 * (e n - e g)
  have hDirectional (u : BetheDirection) :
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => betheProjectedPosition u (x k a))) g n =
      C * Complex.normSq (∑ j : Fin 3, (u.val j : ℂ) * D j n g) := by
    unfold Coelestis.Spectroscopy.oscillatorStrength C D
    rw [bethe_projected_position_matrix_element]
  unfold betheSphereMean
  simp_rw [hDirectional]
  rw [integral_const_mul, bethe_sphere_integral_complex_dipole_sq]
  change C * ((4 * Real.pi / 3) * ∑ j, Complex.normSq (D j n g)) / (4 * Real.pi) =
    (∑ j, C * Complex.normSq (D j n g)) / 3
  rw [← Finset.mul_sum]
  field_simp [Real.pi_ne_zero] <;> ring

/-- The isotropic normalized strengths sum to one when the three Cartesian strengths
each satisfy the TRK electron-count sum rule. -/
theorem bethe_orientation_averaged_weights_sum {ι κ σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ)
    (g : ι) (mass ħ : ℝ)
    (hCartesian : ∀ j : Fin 3, ∑ n : {n : ι // n ≠ g},
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n = (Fintype.card κ : ℝ)) :
    ∑ n : {n : ι // n ≠ g}, betheSphereMean (fun u =>
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => betheProjectedPosition u (x k a))) g n) /
      (Fintype.card κ : ℝ) = 1 := by
  simp_rw [bethe_orientation_averaged_oscillator_strength]
  simp only [← Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => hCartesian j), Fin.sum_univ_three]
  have hElectrons : (Fintype.card κ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card κ ≠ 0)
  field_simp [hElectrons] <;> ring

end Coelestis.NuclearPhysics
