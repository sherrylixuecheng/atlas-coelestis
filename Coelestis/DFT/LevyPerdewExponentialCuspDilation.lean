import Coelestis.DFT.LevyPerdewDensityVariation
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# DF-40 · L¹ dilation of a three-dimensional exponential density with a nuclear cusp

On the three-dimensional Cartesian coordinate space, the radial exponential `exp(-a |x|₂)`
with `a > 0` is smooth away from the nucleus and has a spatial cusp there. Positive coordinate
scaling has an explicit scalar derivative even at the cusp. An integrable slower exponential
dominates the scaling difference quotients, supplying DF-37's hypotheses and the actual L¹
derivative. Its zero integral gives invariance of the tangent pairing under constant potential
shifts. The overall normalization of the profile is omitted. This density result leaves the
energy functional derivative and representability as separate problems.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory Set
open scoped Topology
open QM.ManyBody.CoordinateScaling

/-- Three-dimensional radial exponential on Cartesian coordinates using the Euclidean norm. -/
noncomputable def nuclearExponentialDensity (a : ℝ) (x : Site 3) : ℝ :=
  Real.exp (-(a * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖))

/-- The explicit unit-scale tangent, including its continuous representative at the nucleus. -/
noncomputable def nuclearExponentialDilationTangent (a : ℝ) (x : Site 3) : ℝ :=
  (3 - a * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖) * nuclearExponentialDensity a x

private noncomputable def cartesianToEuclidean : Site 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

private theorem cartesianToEuclidean_ne_zero {x : Site 3} (hx : x ≠ 0) :
    cartesianToEuclidean x ≠ 0 := by
  intro h
  exact hx (cartesianToEuclidean.injective (h.trans (map_zero cartesianToEuclidean).symm))

private theorem nuclearExponentialDensity_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (nuclearExponentialDensity a) := by
  have h : Integrable (QM.Schrodinger.Kato.hydrogen a) :=
    Integrable.of_integral_ne_zero (by
      change (∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-(a * ‖x‖))) ≠ 0
      rw [QM.Schrodinger.Kato.integral_exp_neg_mul_norm ha]
      positivity)
  exact (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable h

/-- The spatial density has a genuine cusp at the nucleus for every positive exponent. -/
theorem nuclearExponentialDensity_not_differentiableAt_zero (a : ℝ) (ha : 0 < a) :
    ¬ DifferentiableAt ℝ (nuclearExponentialDensity a) 0 := by
  intro hDiff
  let e : Site 3 := fun _ => 1
  let b := a * ‖cartesianToEuclidean e‖
  have he : e ≠ 0 := by
    intro he
    have h := congrFun he 0
    norm_num [e] at h
  have hb : 0 < b := mul_pos ha (norm_pos_iff.mpr (cartesianToEuclidean_ne_zero he))
  let f (t : ℝ) := nuclearExponentialDensity a (t • e)
  have hLine : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hfDiff : DifferentiableAt ℝ f 0 := by
    have hSpace : DifferentiableAt ℝ (nuclearExponentialDensity a) ((0 : ℝ) • e) := by
      simpa only [zero_smul] using hDiff
    exact DifferentiableAt.comp (f := fun t : ℝ => t • e) (g := nuclearExponentialDensity a)
      0 hSpace hLine.differentiableAt
  have hf : HasDerivAt f (deriv f 0) 0 := hfDiff.hasDerivAt
  have hFormula (t : ℝ) : f t = Real.exp (-(b * |t|)) := by
    change Real.exp (-(a * ‖cartesianToEuclidean (t • e)‖)) = _
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    congr 1
    dsimp [b]
    ring
  have hEven (t : ℝ) : f (-t) = f t := by rw [hFormula, hFormula, abs_neg]
  have hNeg : HasDerivAt f (-deriv f 0) 0 := by
    have hReflection : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id 0).neg
    have h := hf.comp_of_eq 0 hReflection (by simp)
    simpa only [Function.comp_def, hEven, mul_neg, mul_one] using h
  have hZero : deriv f 0 = 0 := by
    linarith [hf.unique hNeg]
  have hRight : HasDerivWithinAt f (-b) (Ici 0) 0 := by
    have h := QM.Schrodinger.Kato.hasDerivWithinAt_exp_neg_abs 1 b
    simpa only [one_mul, mul_one, ← hFormula] using h
  have hUnique := (uniqueDiffOn_Ici (0 : ℝ) 0 (by simp)).eq_deriv _ hf.hasDerivWithinAt hRight
  linarith

private noncomputable def scaledExponentialDerivative (a : ℝ) (x : Site 3) (s : ℝ) : ℝ :=
  let b := a * ‖cartesianToEuclidean x‖
  (3 * s ^ 2 - b * s ^ 3) * Real.exp (-(b * s))

private theorem hasDerivAt_scaledExponential (a : ℝ) (x : Site 3) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun γ => scaleDensity γ (nuclearExponentialDensity a) x)
      (scaledExponentialDerivative a x s) s := by
  let b := a * ‖cartesianToEuclidean x‖
  have hExp : HasDerivAt (fun γ : ℝ => Real.exp (-(b * γ)))
      (Real.exp (-(b * s)) * (-b)) s := by
    simpa using (((hasDerivAt_id s).const_mul b).neg.exp)
  have hDeriv := (hasDerivAt_pow 3 s).mul hExp
  have hEq : (fun γ => scaleDensity γ (nuclearExponentialDensity a) x) =ᶠ[𝓝 s]
      fun γ : ℝ => γ ^ 3 * Real.exp (-(b * γ)) := by
    filter_upwards [Ioi_mem_nhds hs] with γ hγ
    change γ ^ 3 * Real.exp (-(a * ‖cartesianToEuclidean (γ • x)‖)) = _
    rw [map_smul, norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hγ).le]
    congr 2
    dsimp [b]
    ring
  convert hDeriv.congr_of_eventuallyEq hEq using 1
  dsimp [scaledExponentialDerivative, b]
  norm_num
  ring

private theorem scaledExponentialDerivative_one (a : ℝ) (x : Site 3) :
    scaledExponentialDerivative a x 1 = nuclearExponentialDilationTangent a x := by
  simp [scaledExponentialDerivative, nuclearExponentialDilationTangent,
    nuclearExponentialDensity, cartesianToEuclidean]

private theorem scaledExponentialDerivative_bound (a : ℝ) (ha : 0 < a) (x : Site 3)
    (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
    ‖scaledExponentialDerivative a x s‖ ≤ 44 * nuclearExponentialDensity (a / 4) x := by
  let b := a * ‖cartesianToEuclidean x‖
  have hb : 0 ≤ b := mul_nonneg ha.le (norm_nonneg _)
  have hHalf : (1 / 2 : ℝ) ≤ s := hs.1
  have hNonneg : 0 ≤ s := by linarith
  have hSq : s ^ 2 ≤ 4 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hNonneg hs.2 2
  have hCube : s ^ 3 ≤ 8 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ hNonneg hs.2 3
  have hExp : Real.exp (-(b * s)) ≤ Real.exp (-(b / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hHalf hb])
  have hExpQuarter : Real.exp (-(b * s)) ≤ Real.exp (-(b / 4)) :=
    hExp.trans (Real.exp_le_exp.mpr (by linarith))
  have hLinear : b * Real.exp (-(b * s)) ≤ 4 * Real.exp (-(b / 4)) := by
    have hExpLin : b ≤ 4 * Real.exp (b / 4) := by
      linarith [Real.add_one_le_exp (b / 4)]
    calc
      _ ≤ b * Real.exp (-(b / 2)) := mul_le_mul_of_nonneg_left hExp hb
      _ ≤ (4 * Real.exp (b / 4)) * Real.exp (-(b / 2)) :=
        mul_le_mul_of_nonneg_right hExpLin (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hCoef : ‖3 * s ^ 2 - b * s ^ 3‖ ≤ 12 + 8 * b := by
    calc
      _ ≤ ‖3 * s ^ 2‖ + ‖b * s ^ 3‖ := norm_sub_le _ _
      _ = 3 * s ^ 2 + b * s ^ 3 := by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hCube hb]
  have hWeight : nuclearExponentialDensity (a / 4) x = Real.exp (-(b / 4)) := by
    change Real.exp (-(a / 4 * ‖cartesianToEuclidean x‖)) = _
    congr 1
    dsimp [b]
    ring
  change ‖(3 * s ^ 2 - b * s ^ 3) * Real.exp (-(b * s))‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), hWeight]
  calc
    _ ≤ (12 + 8 * b) * Real.exp (-(b * s)) :=
      mul_le_mul_of_nonneg_right hCoef (Real.exp_nonneg _)
    _ = 12 * Real.exp (-(b * s)) + 8 * (b * Real.exp (-(b * s))) := by ring
    _ ≤ _ := by linarith

private theorem nuclearExponentialDensity_diff_ae (a : ℝ) :
    ∀ᵐ x : Site 3, DifferentiableAt ℝ (nuclearExponentialDensity a) x := by
  filter_upwards [(volume : Measure (Site 3)).ae_ne (0 : Site 3)] with x hx
  have h := QM.Schrodinger.Kato.contDiffAt_hydrogen a (cartesianToEuclidean_ne_zero hx)
  exact (h.differentiableAt (by simp)).comp x cartesianToEuclidean.toContinuousLinearMap.differentiableAt

private theorem nuclearExponentialDilationTangent_ae (a : ℝ) :
    densityDilationTangent (nuclearExponentialDensity a) =ᵐ[volume]
      nuclearExponentialDilationTangent a := by
  filter_upwards [nuclearExponentialDensity_diff_ae a] with x hx
  rw [← scaledExponentialDerivative_one]
  exact (scaleDensity_hasDerivAt_one _ x hx).unique
    (hasDerivAt_scaledExponential a x zero_lt_one)

private theorem nuclearExponentialDilationTangent_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (nuclearExponentialDilationTangent a) := by
  have hNorm : Continuous (fun x : Site 3 => ‖cartesianToEuclidean x‖) :=
    cartesianToEuclidean.continuous.norm
  have hRho : Continuous (nuclearExponentialDensity a) :=
    Real.continuous_exp.comp ((continuous_const.mul hNorm).neg)
  have hTan : Continuous (nuclearExponentialDilationTangent a) :=
    (continuous_const.sub (continuous_const.mul hNorm)).mul hRho
  refine ((nuclearExponentialDensity_integrable (by positivity : 0 < a / 4)).const_mul 44).mono'
    hTan.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [← scaledExponentialDerivative_one]
  exact scaledExponentialDerivative_bound a ha x 1 (by norm_num)

/-- Positive-exponent nuclear cusp profiles satisfy the DF-37 dominated-slope criterion. -/
theorem densityDilationRegularity_of_nuclearExponential (a : ℝ) (ha : 0 < a) :
    DensityDilationRegularity (nuclearExponentialDensity a) := by
  let W (x : Site 3) := 44 * nuclearExponentialDensity (a / 4) x
  refine ⟨nuclearExponentialDensity_diff_ae a,
    (nuclearExponentialDilationTangent_integrable a ha).congr
      (nuclearExponentialDilationTangent_ae a).symm,
    W, (nuclearExponentialDensity_integrable (by positivity : 0 < a / 4)).const_mul 44, ?_⟩
  have hNear : ∀ᶠ γ : ℝ in 𝓝 1, γ ∈ Icc (1 / 2 : ℝ) 2 :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with γ hγ
  exact Filter.Eventually.of_forall fun x => by
    let F (s : ℝ) := scaleDensity s (nuclearExponentialDensity a) x
    change ‖slope F 1 γ‖ ≤ W x
    have hDeriv (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
        HasDerivWithinAt F (scaledExponentialDerivative a x s) (Icc (1 / 2 : ℝ) 2) s :=
      (hasDerivAt_scaledExponential a x (lt_of_lt_of_le (by norm_num) hs.1)).hasDerivWithinAt
    have hOneIn : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by norm_num
    have hBound : ‖F γ - F 1‖ ≤ W x * ‖γ - 1‖ :=
      (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv
        (fun s hs => scaledExponentialDerivative_bound a ha x s hs) hOneIn hγ
    by_cases hOne : γ = 1
    · subst γ
      rw [slope_same, norm_zero]
      dsimp only [W, nuclearExponentialDensity]
      positivity
    have hNorm : ‖γ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hOne)
    rw [slope_def_module, norm_smul, norm_inv]
    calc
      _ ≤ ‖γ - 1‖⁻¹ * (W x * ‖γ - 1‖) :=
        mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := by field_simp

/-- The three-dimensional positive-scale densities realize an L¹ curve with the explicit
exponential tangent at unit scale. -/
theorem exists_scaleDensity_hasDerivAt_L1_of_nuclearExponential (a : ℝ) (ha : 0 < a) :
    ∃ (u : ℝ → (Site 3 →₁[volume] ℝ))
      (hTangent : Integrable (nuclearExponentialDilationTangent a)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ (nuclearExponentialDensity a)) ∧
        HasDerivAt u (hTangent.toL1 (nuclearExponentialDilationTangent a)) 1 := by
  let ρ := nuclearExponentialDensity a
  have hReg := densityDilationRegularity_of_nuclearExponential a ha
  have hρ : Integrable ρ := nuclearExponentialDensity_integrable ha
  have hScale (γ : ℝ) (hγ : 0 < γ) : Integrable (scaleDensity γ ρ) :=
    (hρ.comp_smul hγ.ne').const_mul (γ ^ 3)
  let u (γ : ℝ) : Site 3 →₁[volume] ℝ :=
    if hγ : 0 < γ then (hScale γ hγ).toL1 (scaleDensity γ ρ) else 0
  have hRep (γ : ℝ) (hγ : 0 < γ) : ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ := by
    simpa only [u, dite_eq_left hγ] using (hScale γ hγ).coeFn_toL1
  have hExplicit := nuclearExponentialDilationTangent_integrable a ha
  refine ⟨u, hExplicit, hRep, ?_⟩
  rw [← (Integrable.toL1_eq_toL1_iff _ _ hReg.tangent_integrable hExplicit).2
    (nuclearExponentialDilationTangent_ae a)]
  apply scaleDensity_hasDerivAt_L1 ρ u hReg
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  exact hRep γ hγ

/-- The explicit tangent has zero total mass and is invariant under adding a constant to any
potential for which the tangent pairing is integrable. -/
theorem nuclearExponentialDilationTangent_zero_mass_and_pairing (a : ℝ) (ha : 0 < a) :
    (∫ x, nuclearExponentialDilationTangent a x) = 0 ∧
      ∀ (v : Site 3 → ℝ) (c : ℝ),
        Integrable (fun x => nuclearExponentialDilationTangent a x * v x) →
          (∫ x, nuclearExponentialDilationTangent a x * (v x + c)) =
            ∫ x, nuclearExponentialDilationTangent a x * v x := by
  obtain ⟨u, hTangent, hRep, hDeriv⟩ :=
    exists_scaleDensity_hasDerivAt_L1_of_nuclearExponential a ha
  let M : (Site 3 →₁[volume] ℝ) →L[ℝ] ℝ := L1.integralCLM
  have hMass (γ : ℝ) (hγ : 0 < γ) : M (u γ) = ∫ x, nuclearExponentialDensity a x := by
    have hComp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site 3))
      (nuclearExponentialDensity a) γ (hR := hγ.le)
    change L1.integralCLM (u γ) = _
    rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae (hRep γ hγ)]
    simp only [scaleDensity, integral_const_mul, hComp, Module.finrank_fin_fun, smul_eq_mul]
    field_simp
  have hEq : (fun _ : ℝ => ∫ x, nuclearExponentialDensity a x) =ᶠ[𝓝 1] fun γ => M (u γ) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with γ hγ
    exact (hMass γ hγ).symm
  have hZero := ((M.hasFDerivAt.comp_hasDerivAt 1 hDeriv).congr_of_eventuallyEq hEq).unique
    (hasDerivAt_const 1 (∫ x, nuclearExponentialDensity a x))
  change L1.integralCLM (hTangent.toL1 (nuclearExponentialDilationTangent a)) = 0 at hZero
  rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae hTangent.coeFn_toL1] at hZero
  refine ⟨hZero, fun v c hPair => ?_⟩
  simp_rw [mul_add]
  rw [integral_add hPair (hTangent.mul_const c), integral_mul_const, hZero, zero_mul, add_zero]

end Coelestis.DFT
