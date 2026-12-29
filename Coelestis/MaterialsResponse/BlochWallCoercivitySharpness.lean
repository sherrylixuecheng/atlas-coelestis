import Coelestis.MaterialsResponse.BlochWallH1Coercivity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# MR-22 · Sharp native H¹ Bloch-wall gap

Dilating a nonzero odd smooth bump about the wall center preserves exact
orthogonality to the even translation mode. If the dilation scale is R,
its actual native H¹ Rayleigh quotient is at most κ² + C/R². This
constructs arbitrarily accurate trials and proves that κ² is the optimal
lower-bound constant for the whole-line square. For the second variation
the coefficient is twice this value.
-/

set_option autoImplicit false
open Function Filter MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Topology ENNReal

namespace Coelestis.MaterialsResponse

/-- The canonical real coordinate on one-dimensional Euclidean space. -/
noncomputable abbrev blochWallTrialAxis : ℝ ≃L[ℝ] ℝ^1 :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm

/-- Squared L² mass of the actual native H¹ base coordinate. -/
noncomputable def blochWallH1Mass (U : H1Space 1) : ℝ :=
  ∫ x : ℝ, ((wkpBaseCoordinateCLM U) (blochWallTrialAxis x)) ^ 2

/-- L² pairing with the derivative of the actual translated wall. -/
noncomputable def blochWallH1Pairing (U : H1Space 1) (α κ c : ℝ) : ℝ :=
  let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
  ∫ x, (wkpBaseCoordinateCLM U) (blochWallTrialAxis x) * deriv θ x

/-- The actual whole-line square on native H¹, using the unique weak derivative coordinate. -/
noncomputable def blochWallH1Square (U : H1Space 1) (α κ c : ℝ) : ℝ :=
  let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
  ∫ x, (α * (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (blochWallTrialAxis x) -
    κ * Real.cos (θ x) * (wkpBaseCoordinateCLM U) (blochWallTrialAxis x)) ^ 2

private noncomputable def trialBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private noncomputable def trialSeed (x : ℝ) : ℝ := x * trialBump x

private lemma trialSeed_smooth : ContDiff ℝ (⊤ : ℕ∞) trialSeed :=
  contDiff_id.mul trialBump.contDiff

private lemma trialSeed_support : HasCompactSupport trialSeed :=
  trialBump.hasCompactSupport.mul_left (f := id)

private lemma trialSeed_odd (x : ℝ) : trialSeed (-x) = -trialSeed x := by
  rw [trialSeed, trialBump.neg, trialSeed, neg_mul]

private lemma trialSeed_one : trialSeed 1 = 1 := by
  have h : trialBump 1 = 1 := by
    apply trialBump.one_of_mem_closedBall
    norm_num [trialBump, Metric.mem_closedBall, Real.dist_eq]
  simp only [trialSeed, h, mul_one]

private lemma compact_trial_sq_support {u : ℝ → ℝ} (hs : HasCompactSupport u) :
    HasCompactSupport (fun x => u x ^ 2) := by
  simp only [pow_two]
  change HasCompactSupport (u * u)
  exact hs.mul_right

private lemma trialSeed_mass_pos : 0 < ∫ x, trialSeed x ^ 2 := by
  exact (trialSeed_smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (compact_trial_sq_support trialSeed_support) (fun _ => sq_nonneg _)
    (show trialSeed 1 ^ 2 ≠ 0 by rw [trialSeed_one]; norm_num)

private noncomputable def trialProfile (R c x : ℝ) : ℝ := trialSeed ((x - c) / R)

private lemma trialProfile_smooth (R c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trialProfile R c) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - c) / R) := by fun_prop
  exact trialSeed_smooth.comp h

private lemma trialProfile_support (R c : ℝ) (hR : 0 < R) :
    HasCompactSupport (trialProfile R c) := by
  let e := (Homeomorph.subRight c).trans (Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero hR.ne'))
  have he : trialProfile R c = trialSeed ∘ e := by
    funext x
    change trialSeed ((x - c) / R) = trialSeed ((x - c) * R⁻¹)
    rw [div_eq_mul_inv]
  rw [he]
  exact trialSeed_support.comp_homeomorph e

private lemma trialProfile_derivative (R c x : ℝ) :
    deriv (trialProfile R c) x = deriv trialSeed ((x - c) / R) / R := by
  have hs : HasDerivAt trialSeed (deriv trialSeed ((x - c) / R)) ((x - c) / R) :=
    (trialSeed_smooth.differentiable (by simp) _).hasDerivAt
  have hlin : HasDerivAt (fun y : ℝ => (y - c) / R) (1 / R) x :=
    ((hasDerivAt_id x).sub_const c).div_const R
  change deriv (fun y => trialSeed ((y - c) / R)) x = _
  simpa only [Function.comp_def, mul_one_div] using (hs.comp x hlin).deriv

private lemma trial_dilation_integral (f : ℝ → ℝ) (R c : ℝ) (hR : 0 < R) :
    (∫ x, f ((x - c) / R)) = R * ∫ x, f x := by
  calc
    _ = ∫ x, f (x / R) := (measurePreserving_sub_right (volume : Measure ℝ) c).integral_comp
      (Homeomorph.subRight c).measurableEmbedding (fun x => f (x / R))
    _ = _ := by simpa only [abs_of_pos hR, smul_eq_mul] using Measure.integral_comp_div f R

private lemma trialProfile_mass (R c : ℝ) (hR : 0 < R) :
    (∫ x, trialProfile R c x ^ 2) = R * ∫ x, trialSeed x ^ 2 :=
  trial_dilation_integral (fun x => trialSeed x ^ 2) R c hR

private lemma trialProfile_derivative_mass (R c : ℝ) (hR : 0 < R) :
    (∫ x, deriv (trialProfile R c) x ^ 2) = (∫ x, deriv trialSeed x ^ 2) / R := by
  calc
    _ = ∫ x, R⁻¹ ^ 2 * deriv trialSeed ((x - c) / R) ^ 2 := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (deriv (trialProfile R c) x) ^ 2 = _
      rw [trialProfile_derivative, div_eq_mul_inv, mul_pow, mul_comm]
    _ = _ := by
      rw [integral_const_mul, trial_dilation_integral (fun x => deriv trialSeed x ^ 2) R c hR]
      field_simp [hR.ne'] <;> ring

private lemma sharp_wall_hasDerivAt (θ : ℝ → ℝ) (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c)))) (x : ℝ) :
    HasDerivAt θ (κ / α * Real.sin (θ x)) x := by
  have h := (blochWall_minimizer α κ hα hκ).2.2.1 (x - c)
  have hshift : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
  rw [hθ]
  simpa only [Function.comp_def, mul_one] using h.comp x hshift

private lemma sharp_wall_derivative_even (θ : ℝ → ℝ) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c)))) (y : ℝ) :
    deriv θ (-y + c) = deriv θ (y + c) := by
  rw [(sharp_wall_hasDerivAt θ α κ c hα hκ hθ (-y + c)).deriv,
    (sharp_wall_hasDerivAt θ α κ c hα hκ hθ (y + c)).deriv, hθ]
  simp only [add_sub_cancel_right, mul_neg, Real.exp_neg,
    Real.arctan_inv_of_pos (Real.exp_pos (κ / α * y))]
  rw [show 2 * (Real.pi / 2 - Real.arctan (Real.exp (κ / α * y))) =
    Real.pi - 2 * Real.arctan (Real.exp (κ / α * y)) by ring, Real.sin_pi_sub]

private lemma trialProfile_orth (θ : ℝ → ℝ) (α κ c R : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c)))) :
    (∫ x, trialProfile R c x * deriv θ x) = 0 := by
  let f (x : ℝ) := trialProfile R c x * deriv θ x
  let g (x : ℝ) := f (x + c)
  have hcenter : (∫ x, g x) = ∫ x, f x :=
    (measurePreserving_add_right (volume : Measure ℝ) c).integral_comp
      (Homeomorph.addRight c).measurableEmbedding f
  have hodd (x : ℝ) : g (-x) = -g x := by
    dsimp only [g, f, trialProfile]
    simp only [add_sub_cancel_right, neg_div, trialSeed_odd,
      sharp_wall_derivative_even θ α κ c hα hκ hθ, neg_mul]
  have hreflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g
  have hn : (∫ x, g (-x)) = ∫ x, -g x :=
    integral_congr_ae (ae_of_all _ hodd)
  change (∫ x, g (-x)) = ∫ x, g x at hreflect
  rw [hn, integral_neg] at hreflect
  change (∫ x, f x) = 0
  linarith only [hcenter, hreflect]

private lemma sharp_wall_compact_upper
    (θ u v : ℝ → ℝ) (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) (hus : HasCompactSupport u) :
    (∫ x, (α * v x - κ * Real.cos (θ x) * u x) ^ 2) ≤
      κ ^ 2 * (∫ x, u x ^ 2) + α ^ 2 * (∫ x, v x ^ 2) := by
  let b (x : ℝ) := -κ * Real.cos (θ x)
  let b' (x : ℝ) := κ ^ 2 / α * Real.sin (θ x) ^ 2
  let A (x : ℝ) := α * v x + b x * u x
  let d (x : ℝ) := b' x * u x ^ 2 + 2 * b x * u x * v x
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x =>
    (sharp_wall_hasDerivAt θ α κ c hα hκ hθ x).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hvs : HasCompactSupport v := by
    rw [← show deriv u = v from funext fun x => (hu x).deriv]
    exact hus.deriv
  have hb (x : ℝ) : HasDerivAt b (b' x) x := by
    refine ((sharp_wall_hasDerivAt θ α κ c hα hκ hθ x).cos.const_mul (-κ)).congr_deriv ?_
    dsimp only [b']
    ring
  have hbc : Continuous b := (Real.continuous_cos.comp hθc).const_mul _
  have hb'c : Continuous b' := ((Real.continuous_sin.comp hθc).pow 2).const_mul _
  have hb'nonneg (x : ℝ) : 0 ≤ b' x := by dsimp only [b']; positivity
  have hcoef (x : ℝ) : b x ^ 2 + α * b' x = κ ^ 2 := by
    dsimp only [b, b']
    have he : α * (κ ^ 2 / α * Real.sin (θ x) ^ 2) = κ ^ 2 * Real.sin (θ x) ^ 2 := by
      field_simp [hα.ne']
    rw [he]
    linear_combination κ ^ 2 * Real.sin_sq_add_cos_sq (θ x)
  have hAc : Continuous A := (hv.const_mul _).add (hbc.mul huc)
  have hAs : HasCompactSupport A := by
    change HasCompactSupport (((fun _ : ℝ => α) * v) + b * u)
    exact (hvs.mul_left (f := fun _ => α)).add (hus.mul_left (f := b))
  have hAd : Integrable (fun x => A x ^ 2) :=
    (hAc.pow 2).integrable_of_hasCompactSupport (compact_trial_sq_support hAs)
  have hUi : Integrable (fun x => u x ^ 2) :=
    (huc.pow 2).integrable_of_hasCompactSupport (compact_trial_sq_support hus)
  have hVi : Integrable (fun x => v x ^ 2) :=
    (hv.pow 2).integrable_of_hasCompactSupport (compact_trial_sq_support hvs)
  have hDer (x : ℝ) : HasDerivAt (fun y => b y * u y ^ 2) (d x) x := by
    simp only [pow_two]
    refine ((hb x).mul ((hu x).mul (hu x))).congr_deriv ?_
    simp only [d, Pi.mul_apply]
    ring
  have hProdS : HasCompactSupport (fun y => b y * u y ^ 2) := by
    change HasCompactSupport (b * (fun y => u y ^ 2))
    exact (compact_trial_sq_support hus).mul_left (f := b)
  have hDi : Integrable d := by
    have hdc : Continuous d := by dsimp only [d]; fun_prop
    apply hdc.integrable_of_hasCompactSupport
    rw [← show deriv (fun y => b y * u y ^ 2) = d from funext fun x => (hDer x).deriv]
    exact hProdS.deriv
  have hD0 : (∫ x, d x) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hDer hDi
    ((hbc.mul (huc.pow 2)).integrable_of_hasCompactSupport hProdS)
  let P (x : ℝ) := κ ^ 2 * u x ^ 2 + α ^ 2 * v x ^ 2
  have hPi : Integrable P := (hUi.const_mul _).add (hVi.const_mul _)
  have hpoint (x : ℝ) : A x ^ 2 ≤ P x + α * d x := by
    have hEq : A x ^ 2 + 2 * α * b' x * u x ^ 2 = P x + α * d x := by
      dsimp only [A, P, d]
      linear_combination u x ^ 2 * hcoef x
    linarith only [hEq, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα.le)
      (hb'nonneg x)) (sq_nonneg (u x))]
  have hUpper := integral_mono hAd (hPi.add (hDi.const_mul α)) hpoint
  calc
    (∫ x, (α * v x - κ * Real.cos (θ x) * u x) ^ 2) = ∫ x, A x ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp only [A, b]; ring
    _ ≤ ∫ x, P x + α * d x := hUpper
    _ = _ := by
      rw [integral_add hPi (hDi.const_mul α), integral_const_mul, hD0, mul_zero, add_zero]
      dsimp only [P]
      rw [integral_add (hUi.const_mul _) (hVi.const_mul _), integral_const_mul, integral_const_mul]

private lemma sharp_axis_measurePreserving :
    MeasurePreserving blochWallTrialAxis volume (domainMeasure 1 Set.univ) := by
  have heq : (blochWallTrialAxis : ℝ → ℝ^1) =
      WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext t
    simp [PiLp.equivOfUnique_symm_apply]
  rw [heq]
  simpa only [domainMeasure, Measure.restrict_univ] using
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma sharp_lift_native (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    ∃ U : H1Space 1,
      (fun x : ℝ => (wkpBaseCoordinateCLM U) (blochWallTrialAxis x)) =ᵐ[volume] f ∧
      (fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U)
        (blochWallTrialAxis x)) =ᵐ[volume] deriv f := by
  let g := f ∘ blochWallTrialAxis.symm
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp blochWallTrialAxis.symm.contDiff
  have hgs : HasCompactSupport g := hs.comp_homeomorph blochWallTrialAxis.symm.toHomeomorph
  let U : H1Space 1 := mkWkpSpaceOnOfContDiff (f := g) hg hgs
  have hbase : ((wkpBaseCoordinateCLM U : DerivLp 1 2 Set.univ) : ℝ^1 → ℝ)
      =ᵐ[domainMeasure 1 Set.univ] g := by
    simpa only [U, wkpBaseCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv] using
      (mkWkpSpaceOnOfContDiff_apply_ae (n := 1) (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := Set.univ) (f := g) hg hgs (baseIndex 1 1))
  have hderiv : ((wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U : DerivLp 1 2 Set.univ) :
      ℝ^1 → ℝ) =ᵐ[domainMeasure 1 Set.univ] fun x => (∂[0] g) x := by
    simpa only [U, wkpCoordinateCLM_apply, singleDerivIndex_toList, PDE.iteratedPartialDeriv] using
      (mkWkpSpaceOnOfContDiff_apply_ae (n := 1) (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := Set.univ) (f := g) hg hgs (singleDerivIndex (n := 1) 0))
  have hcomp : g ∘ blochWallTrialAxis = f := by
    funext t
    simp only [Function.comp_apply, g, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨U, ?_, ?_⟩
  · have h := sharp_axis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hbase
    rw [hcomp] at h
    exact h
  · refine (sharp_axis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hderiv).trans ?_
    exact ae_of_all _ fun x => by
      change (∂[0] g) (blochWallTrialAxis x) = deriv f x
      rw [← hcomp]
      exact (PDE.deriv_comp_equivOfUnique_symm g x (hg.differentiable (by simp)).differentiableAt).symm

/-- Dilated odd native H¹ tests approach the gap from above at rate at most C/R². -/
theorem blochWall_H1_quantitative_sharp_trials (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ U : H1Space 1, blochWallH1Pairing U α κ c = 0 ∧ 0 < blochWallH1Mass U ∧
        blochWallH1Square U α κ c ≤ (κ ^ 2 + C / R ^ 2) * blochWallH1Mass U := by
  let M := ∫ x, trialSeed x ^ 2
  let D := ∫ x, deriv trialSeed x ^ 2
  let C := α ^ 2 * D / M
  have hM : 0 < M := trialSeed_mass_pos
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (sq_nonneg α) hD) hM.le
  refine ⟨C, hC, ?_⟩
  intro R hR
  let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
  let u := trialProfile R c
  have huc : ContDiff ℝ (⊤ : ℕ∞) u := trialProfile_smooth R c
  have huc1 : ContDiff ℝ 1 u := huc.of_le (by simp)
  have hus : HasCompactSupport u := trialProfile_support R c hR
  obtain ⟨U, hU, hV⟩ := sharp_lift_native u huc hus
  have hMass : blochWallH1Mass U = R * M := by
    calc
      _ = ∫ x, u x ^ 2 := integral_congr_ae (hU.mono fun x hx => congrArg (· ^ 2) hx)
      _ = _ := trialProfile_mass R c hR
  have hOrth : blochWallH1Pairing U α κ c = 0 := by
    calc
      _ = ∫ x, u x * deriv θ x :=
        integral_congr_ae (hU.mono fun x hx =>
          congrArg (fun t : ℝ => t * deriv θ x) hx)
      _ = _ := trialProfile_orth θ α κ c R hα hκ rfl
  have hSquare : blochWallH1Square U α κ c =
      ∫ x, (α * deriv u x - κ * Real.cos (θ x) * u x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hU, hV] with x hx hx'
    change (α * (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (blochWallTrialAxis x) -
      κ * Real.cos (θ x) * (wkpBaseCoordinateCLM U) (blochWallTrialAxis x)) ^ 2 = _
    rw [hx, hx']
  refine ⟨U, hOrth, hMass.symm ▸ mul_pos hR hM, ?_⟩
  rw [hMass, hSquare]
  calc
    _ ≤ κ ^ 2 * (∫ x, u x ^ 2) + α ^ 2 * ∫ x, deriv u x ^ 2 :=
      sharp_wall_compact_upper θ u (deriv u) α κ c hα hκ rfl
        (fun x => (huc1.differentiable one_ne_zero x).hasDerivAt) huc1.continuous_deriv_one hus
    _ = κ ^ 2 * (R * M) + α ^ 2 * (D / R) := by
      rw [show (∫ x, u x ^ 2) = R * M from trialProfile_mass R c hR,
        show (∫ x, deriv u x ^ 2) = D / R from trialProfile_derivative_mass R c hR]
    _ = _ := by
      dsimp only [C]
      field_simp [hR.ne', hM.ne'] <;> ring

/-- Nonzero orthogonal native H¹ trials can approach κ² to any positive error. -/
theorem blochWall_H1_sharp_to_error (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : H1Space 1, blochWallH1Pairing U α κ c = 0 ∧ 0 < blochWallH1Mass U ∧
      blochWallH1Square U α κ c < (κ ^ 2 + ε) * blochWallH1Mass U := by
  obtain ⟨C, hC, hTrial⟩ := blochWall_H1_quantitative_sharp_trials α κ c hα hκ
  let R := 1 + Real.sqrt (C / ε)
  have hs : 0 ≤ Real.sqrt (C / ε) := Real.sqrt_nonneg _
  have hR : 0 < R := add_pos_of_pos_of_nonneg one_pos hs
  have hsR : Real.sqrt (C / ε) < R := by dsimp only [R]; linarith
  have hsmall : C / R ^ 2 < ε := by
    apply (div_lt_iff₀ (pow_pos hR _)).2
    have hsq := (sq_lt_sq₀ hs hR.le).2 hsR
    rw [Real.sq_sqrt (div_nonneg hC hε.le)] at hsq
    simpa only [mul_comm ε] using (div_lt_iff₀ hε).1 hsq
  obtain ⟨U, hOrth, hMass, hQ⟩ := hTrial R hR
  exact ⟨U, hOrth, hMass, hQ.trans_lt
    (mul_lt_mul_of_pos_right (add_lt_add_right hsmall (κ ^ 2)) hMass)⟩

/-- Exactly the constants at most κ² bound the translated wall's native H¹ square on its orthogonal space. -/
theorem blochWall_H1_optimal_coercivity_constant
    (α κ c coefficient : ℝ) (hα : 0 < α) (hκ : 0 < κ) :
    (∀ U : H1Space 1, blochWallH1Pairing U α κ c = 0 →
      coefficient * blochWallH1Mass U ≤ blochWallH1Square U α κ c) ↔ coefficient ≤ κ ^ 2 := by
  constructor
  · intro h
    by_contra! hCoefficient
    obtain ⟨U, hOrth, hM, hQ⟩ :=
      blochWall_H1_sharp_to_error α κ c hα hκ (coefficient - κ ^ 2) (sub_pos.mpr hCoefficient)
    have he : κ ^ 2 + (coefficient - κ ^ 2) = coefficient := by ring
    rw [he] at hQ
    exact (h U hOrth).not_gt hQ
  · intro hCoefficient U hOrth
    have hMass : 0 ≤ blochWallH1Mass U := integral_nonneg fun _ => sq_nonneg _
    have hGap : κ ^ 2 * blochWallH1Mass U ≤ blochWallH1Square U α κ c := by
      simpa only [blochWallH1Mass, blochWallH1Square] using
        blochWall_coercive_orthogonal_H1 U α κ c hα hκ
          (by simpa only [blochWallH1Pairing] using hOrth)
    exact (mul_le_mul_of_nonneg_right hCoefficient hMass).trans hGap

end Coelestis.MaterialsResponse
