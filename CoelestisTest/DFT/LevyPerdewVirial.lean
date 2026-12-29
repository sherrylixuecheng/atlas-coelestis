import Coelestis.DFT.LevyPerdewVirial

/-! # DF-22 · Tests of the Levy–Perdew virial statements

The first two examples realize the hypotheses with the zero potential (consistency checks).
The section `NonzeroPotential` realizes them with a nonzero density and potential. -/

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem regular_zero_potential (n : ℝ³ → ℝ) :
    VirialPotentialRegularity n (fun _ => 0) := by
  constructor
  · exact Filter.Eventually.of_forall fun _ => differentiableAt_const 0
  · simp [aestronglyMeasurable_const]
  · simp
  · simp [aestronglyMeasurable_const]
  · refine ⟨Set.univ, Filter.univ_mem, fun _ => 0, integrable_zero _ _ _, ?_⟩
    exact Filter.Eventually.of_forall fun _ => by simp

/-- The exchange hypotheses hold with zero exchange functional and potential. -/
example (n : ℝ³ → ℝ) :
    (0 : ℝ) = -potentialVirial n (fun _ => 0) := by
  apply levyPerdew_exchange_virial n (fun _ => 0) (fun _ => 0)
  · exact regular_zero_potential n
  · simpa [scaledPotentialPairing] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · simp

/-- An affine coupling curve gives zero virial with reference exchange–correlation
energy minus one and correlation kinetic energy one. -/
example (n : ℝ³ → ℝ) :
    (-1 : ℝ) + (3 - 2) = -potentialVirial n (fun _ => 0) := by
  let E : ℝ → ℝ := fun γ => γ ^ 2 - 2 * γ
  let F : ℝ → ℝ := fun coupling => 3 + 4 * coupling
  have hVariation :
      HasDerivAt (fun γ => E γ - scaledPotentialPairing n (fun _ => 0) γ) 0 1 := by
    simp only [scaledPotentialPairing, mul_zero, integral_zero, sub_zero]
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).sub
      ((hasDerivAt_id (1 : ℝ)).const_mul 2) using 1
    · funext γ
      simp [E, Pi.sub_apply, Pi.pow_apply]
    · norm_num
  have hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * (F γ⁻¹ - 2) - γ * 6 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with γ hγ
    dsimp [E, F]
    field_simp
    ring
  have hCoupling : HasDerivAt F 4 1 := by
    simpa [F] using ((hasDerivAt_id (1 : ℝ)).const_mul 4).const_add 3
  have hVirial := levyPerdew_xc_virial n (fun _ => 0) E F 3 4 2 6
    (regular_zero_potential n) hVariation hScale hCoupling (by norm_num [F])
  norm_num [E] at hVirial ⊢
  exact hVirial

/-! ## A nonzero linear potential on a half-ball density

Take `a ≠ 0`, the open half-ball `S = {r | 0 < ⟪a, r⟫, ‖r‖ < 1}` and the density `n = 1_S`.
The potential `v(r) = ⟪a, r⟫` is homogeneous of degree one, so the pairing is
`∫ n(r) v(r/γ) dr = γ⁻¹ D` with the dipole moment `D = ∫_S ⟪a, r⟫ dr > 0`, and its gradient is the
constant `a`. Known answer: `potentialVirial n v = D`. Both virial theorems are then applied
with every regularity hypothesis realized by this nonzero density and potential: the exchange
witness has `E γ = −γ D` and exchange energy `E 1 = −D < 0`; the exchange–correlation witness has
`F λ = 2 + λ`, `T = 2`, `W = 1`, `Ts = 1`, `U = 3 + D`.
-/

section NonzeroPotential

open scoped InnerProductSpace

variable (a : ℝ³)

/-- The open half-ball on the positive side of `a`. -/
private noncomputable def halfBall : Set ℝ³ := {r | 0 < ⟪a, r⟫_ℝ} ∩ Metric.ball 0 1

/-- Unit density on the half-ball. -/
private noncomputable def halfBallDensity : ℝ³ → ℝ := (halfBall a).indicator fun _ => 1

/-- Linear potential `v(r) = ⟪a, r⟫`. -/
private noncomputable def linearPotential : ℝ³ → ℝ := fun r => ⟪a, r⟫_ℝ

/-- Dipole moment `D = ∫_S ⟪a, r⟫ dr`. -/
private noncomputable def dipole : ℝ := ∫ r, (halfBall a).indicator (linearPotential a) r

private lemma halfBall_isOpen : IsOpen (halfBall a) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter Metric.isOpen_ball

private lemma density_mul (f : ℝ³ → ℝ) (r : ℝ³) :
    halfBallDensity a r * f r = (halfBall a).indicator f r := by
  by_cases hr : r ∈ halfBall a <;> simp [halfBallDensity, hr]

private lemma linearPotential_hasFDerivAt (r : ℝ³) :
    HasFDerivAt (linearPotential a) (InnerProductSpace.toDual ℝ ℝ³ a) r :=
  (InnerProductSpace.toDual ℝ ℝ³ a).hasFDerivAt

/-- Known answer: the gradient of `⟪a, ·⟫` is `a`. -/
private lemma gradient_linearPotential (r : ℝ³) : gradient (linearPotential a) r = a :=
  (hasGradientAt_iff_hasFDerivAt.2 (linearPotential_hasFDerivAt a r)).gradient

private lemma linearPotential_scale (γ : ℝ) (r : ℝ³) :
    linearPotential a (γ⁻¹ • r) = γ⁻¹ * linearPotential a r :=
  real_inner_smul_right a r γ⁻¹

private lemma indicator_integrable : Integrable ((halfBall a).indicator (linearPotential a)) := by
  rw [integrable_indicator_iff (halfBall_isOpen a).measurableSet]
  have hCont : Continuous (linearPotential a) := continuous_const.inner continuous_id
  exact (hCont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ³) 1)).mono_set
    (Set.inter_subset_right.trans Metric.ball_subset_closedBall)

private lemma pairing_eq (γ : ℝ) :
    scaledPotentialPairing (halfBallDensity a) (linearPotential a) γ = γ⁻¹ * dipole a := by
  unfold scaledPotentialPairing dipole
  rw [← integral_const_mul]
  congr 1
  funext r
  rw [linearPotential_scale]
  by_cases hr : r ∈ halfBall a <;> simp [halfBallDensity, hr]

/-- Known answer: the virial of the linear potential is the dipole moment. -/
private lemma potentialVirial_eq :
    potentialVirial (halfBallDensity a) (linearPotential a) = dipole a := by
  unfold potentialVirial dipole
  congr 1
  funext r
  rw [gradient_linearPotential]
  by_cases hr : r ∈ halfBall a <;> simp [halfBallDensity, hr, linearPotential, real_inner_comm]

private lemma inv_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hy : y ∈ Set.Icc (1 / 2 : ℝ) 2) : |x⁻¹ - y⁻¹| ≤ 4 * |x - y| := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hxy : 1 / 4 ≤ x * y := by nlinarith [hx.1, hy.1]
  rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm,
    div_le_iff₀ (mul_pos hx0 hy0)]
  nlinarith [abs_nonneg (x - y)]

private lemma regularity :
    VirialPotentialRegularity (halfBallDensity a) (linearPotential a) := by
  have hS := (halfBall_isOpen a).measurableSet
  have hCont : Continuous (linearPotential a) := continuous_const.inner continuous_id
  constructor
  · exact Filter.Eventually.of_forall fun r => (linearPotential_hasFDerivAt a r).differentiableAt
  · refine Filter.Eventually.of_forall fun γ => ?_
    rw [show (fun r => halfBallDensity a r * linearPotential a (γ⁻¹ • r)) =
      (halfBall a).indicator (fun r => linearPotential a (γ⁻¹ • r)) from
        funext fun r => density_mul a (fun r => linearPotential a (γ⁻¹ • r)) r]
    exact ((hCont.comp (continuous_const_smul γ⁻¹)).measurable.indicator hS).aestronglyMeasurable
  · rw [show (fun r => halfBallDensity a r * linearPotential a r) =
      (halfBall a).indicator (linearPotential a) from funext fun r => density_mul a _ r]
    exact indicator_integrable a
  · simp_rw [gradient_linearPotential]
    rw [show (fun r => halfBallDensity a r * ⟪r, a⟫_ℝ) =
      (halfBall a).indicator (fun r => ⟪r, a⟫_ℝ) from
        funext fun r => density_mul a (fun r => ⟪r, a⟫_ℝ) r]
    exact ((continuous_id.inner continuous_const).measurable.indicator hS).aestronglyMeasurable
  · refine ⟨Set.Icc (1 / 2) 2, Icc_mem_nhds (by norm_num) (by norm_num),
      fun r => 4 * (halfBall a).indicator (linearPotential a) r,
      (indicator_integrable a).const_mul 4, Filter.Eventually.of_forall fun r => ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [Real.dist_eq, Real.coe_nnabs, linearPotential_scale]
    by_cases hr : r ∈ halfBall a
    · simp only [halfBallDensity, Set.indicator_of_mem hr, one_mul]
      rw [← sub_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [inv_lipschitz hx hy, abs_nonneg (linearPotential a r), abs_nonneg (x - y)]
    · simp [halfBallDensity, Set.indicator_of_notMem hr]

/-- The dipole moment of the half-ball is positive. -/
private lemma dipole_pos (ha : a ≠ 0) : 0 < dipole a := by
  have hNonneg : 0 ≤ (halfBall a).indicator (linearPotential a) := fun r => by
    by_cases hr : r ∈ halfBall a
    · simp only [Set.indicator_of_mem hr]; exact hr.1.le
    · simp [Set.indicator_of_notMem hr]
  unfold dipole
  rw [integral_pos_iff_support_of_nonneg hNonneg (indicator_integrable a), Set.support_indicator]
  have hSub : halfBall a ⊆ halfBall a ∩ Function.support (linearPotential a) :=
    fun r hr => ⟨hr, hr.1.ne'⟩
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hSub)
  have hNorm : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine (halfBall_isOpen a).measure_pos _ ⟨(2 * ‖a‖)⁻¹ • a, ?_, ?_⟩
  · show 0 < ⟪a, (2 * ‖a‖)⁻¹ • a⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_eq_div, div_lt_one (by positivity)]
    linarith

/-- DF-22.1 with a nonzero density and potential: the exchange energy `E 1 = −D` is negative. -/
example (ha : a ≠ 0) :
    (fun γ : ℝ => -γ * dipole a) 1 = -potentialVirial (halfBallDensity a) (linearPotential a) ∧
      (fun γ : ℝ => -γ * dipole a) 1 < 0 := by
  refine ⟨levyPerdew_exchange_virial _ _ (fun γ : ℝ => -γ * dipole a) (regularity a) ?_ ?_, by simpa using dipole_pos a ha⟩
  · have hFun : (fun γ => (fun γ : ℝ => -γ * dipole a) γ -
        scaledPotentialPairing (halfBallDensity a) (linearPotential a) γ) =
        fun γ => -γ * dipole a - γ⁻¹ * dipole a := by
      funext γ
      rw [pairing_eq]
    rw [hFun]
    have h := (((hasDerivAt_id (1 : ℝ)).neg).mul_const (dipole a)).sub
      ((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (dipole a))
    refine h.congr_deriv ?_
    norm_num
  · exact Filter.Eventually.of_forall fun γ => by simp

/-- DF-22.2 with a nonzero density and potential and a nonconstant coupling curve. -/
example :
    let E : ℝ → ℝ := fun γ => γ ^ 2 * ((2 + γ⁻¹) - 1) - γ * (3 + dipole a)
    E 1 + (2 - 1) = -potentialVirial (halfBallDensity a) (linearPotential a) := by
  intro E
  refine levyPerdew_xc_virial _ _ E (fun c => 2 + c) 2 1 1 (3 + dipole a) (regularity a) ?_
    (Filter.EventuallyEq.refl _ _) ?_ (by norm_num)
  · have hFun : (fun γ => E γ -
        scaledPotentialPairing (halfBallDensity a) (linearPotential a) γ) =
        fun γ => γ ^ 2 * ((2 + γ⁻¹) - 1) - γ * (3 + dipole a) - γ⁻¹ * dipole a := by
      funext γ
      rw [pairing_eq]
    rw [hFun]
    have hInv := hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have h := (((hasDerivAt_pow 2 (1 : ℝ)).mul ((hInv.const_add 2).sub_const 1)).sub
      ((hasDerivAt_id (1 : ℝ)).mul_const (3 + dipole a))).sub (hInv.mul_const (dipole a))
    refine h.congr_deriv ?_
    norm_num
  · simpa using (hasDerivAt_id (1 : ℝ)).const_add 2

/-- The half-ball witness is realized: `ℝ³` has a nonzero vector. -/
example : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
  intro h
  have := congrArg (fun x : ℝ³ => x 0) h
  simp at this

end NonzeroPotential

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====

open scoped InnerProductSpace

/-- The unit-ball density `n = 1_{‖r − a‖ ≤ 1}` centred at `a`. -/
private noncomputable def ballDensity (a : ℝ³) : ℝ³ → ℝ :=
  (Metric.closedBall a 1).indicator fun _ => 1

private theorem ballDensity_measurable (a : ℝ³) : Measurable (ballDensity a) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

/-- The gradient of the linear potential `r ↦ ⟪a, r⟫` is `a` everywhere. -/
private theorem gradient_inner_left (a r : ℝ³) :
    gradient (fun x : ℝ³ => ⟪a, x⟫_ℝ) r = a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hDual : InnerProductSpace.toDual ℝ ℝ³ a = innerSL ℝ a := by
    ext y
    rfl
  rw [hDual]
  exact (innerSL ℝ a).hasFDerivAt

private theorem ballDensity_inner_integrable (a : ℝ³) :
    Integrable (fun r => ballDensity a r * ⟪a, r⟫_ℝ) := by
  have hEq : (fun r => ballDensity a r * ⟪a, r⟫_ℝ) =
      (Metric.closedBall a 1).indicator fun r => ⟪a, r⟫_ℝ := by
    funext r
    by_cases hr : r ∈ Metric.closedBall a 1 <;> simp [ballDensity, hr]
  rw [hEq, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact (continuous_const.inner continuous_id).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

/-- `γ ↦ c γ⁻¹` is `4|c|`-Lipschitz for `γ > 1/2`. -/
private theorem lipschitzOn_const_mul_inv (c : ℝ) :
    LipschitzOnWith (Real.nnabs (4 * |c|)) (fun γ : ℝ => c * γ⁻¹) (Set.Ioi (1 / 2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Set.mem_Ioi] at hx hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq, ← mul_sub,
    abs_mul, inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
  have hxy : 1 / 4 < x * y := by nlinarith
  have hc := abs_nonneg c
  have hd := abs_nonneg (x - y)
  rw [mul_div_assoc', div_le_iff₀ (mul_pos hx0 hy0)]
  nlinarith [mul_nonneg hc hd]

/-- Non-vacuity with a nonzero potential: the unit-ball density and the linear potential
`v(r) = ⟪a, r⟫` satisfy every regularity condition. -/
private theorem regular_ball_linear (a : ℝ³) :
    VirialPotentialRegularity (ballDensity a) (fun r => ⟪a, r⟫_ℝ) where
  gradient_exists := Filter.Eventually.of_forall fun r =>
    ((innerSL ℝ a).differentiableAt (x := r))
  pairing_measurable := Filter.Eventually.of_forall fun γ =>
    ((ballDensity_measurable a).mul (by fun_prop)).aestronglyMeasurable
  pairing_integrable := ballDensity_inner_integrable a
  virial_measurable := by
    simp only [gradient_inner_left]
    exact ((ballDensity_measurable a).mul (by fun_prop)).aestronglyMeasurable
  domination := by
    refine ⟨Set.Ioi (1 / 2), Ioi_mem_nhds (by norm_num),
      fun r => 4 * |ballDensity a r * ⟪a, r⟫_ℝ|,
      ((ballDensity_inner_integrable a).abs.const_mul 4), Filter.Eventually.of_forall fun r => ?_⟩
    have hEq : (fun γ : ℝ => ballDensity a r * ⟪a, γ⁻¹ • r⟫_ℝ) =
        fun γ => (ballDensity a r * ⟪a, r⟫_ℝ) * γ⁻¹ := by
      funext γ
      rw [inner_smul_right]
      ring
    rw [hEq]
    exact lipschitzOn_const_mul_inv _

/-- Known answer (Euler's relation): for a linear potential `r·∇v(r) = v(r)`, so the virial
equals the unit-scale pairing. -/
example (a : ℝ³) :
    potentialVirial (ballDensity a) (fun r => ⟪a, r⟫_ℝ) =
      scaledPotentialPairing (ballDensity a) (fun r => ⟪a, r⟫_ℝ) 1 := by
  simp only [potentialVirial, scaledPotentialPairing, gradient_inner_left, inv_one, one_smul,
    real_inner_comm]

/-- The exchange statement applies with a nonzero linear potential: with
`c = ∫ n ⟪a, r⟫` the pairing is `c γ⁻¹`, and the degree-one curve `E γ = −c γ` is stationary
against it. -/
example (a : ℝ³) :
    -(∫ r, ballDensity a r * ⟪a, r⟫_ℝ) =
      -potentialVirial (ballDensity a) (fun r => ⟪a, r⟫_ℝ) := by
  set c := ∫ r, ballDensity a r * ⟪a, r⟫_ℝ with hc
  have hPair : ∀ γ : ℝ,
      scaledPotentialPairing (ballDensity a) (fun r => ⟪a, r⟫_ℝ) γ = c * γ⁻¹ := by
    intro γ
    have hInt : (fun r => ballDensity a r * ⟪a, γ⁻¹ • r⟫_ℝ) =
        fun r => γ⁻¹ * (ballDensity a r * ⟪a, r⟫_ℝ) := by
      funext r
      rw [inner_smul_right]
      ring
    rw [scaledPotentialPairing, hInt, integral_const_mul, hc, mul_comm]
  have hVariation : HasDerivAt (fun γ => -c * γ -
      scaledPotentialPairing (ballDensity a) (fun r => ⟪a, r⟫_ℝ) γ) 0 1 := by
    simp only [hPair]
    have h := ((hasDerivAt_id (1 : ℝ)).const_mul (-c)).sub
      ((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul c)
    convert h using 1
    · funext γ
      simp only [Pi.sub_apply, id]
    · norm_num
  have h := levyPerdew_exchange_virial (ballDensity a) (fun r => ⟪a, r⟫_ℝ) (fun γ => -c * γ)
    (regular_ball_linear a) hVariation (Filter.Eventually.of_forall fun γ => by ring)
  simpa using h

/-- Known answer, nonzero virial: for the ball centred at `a` with `‖a‖ = 2`, the linear
potential satisfies `⟪a, r⟫ ≥ ‖a‖² − ‖a‖ = 2` on the ball, so the virial is positive. -/
example (a : ℝ³) (ha : ‖a‖ = 2) :
    0 < potentialVirial (ballDensity a) (fun r => ⟪a, r⟫_ℝ) := by
  have hB : MeasurableSet (Metric.closedBall a 1) := Metric.isClosed_closedBall.measurableSet
  have hEq : (fun r => ballDensity a r * ⟪r, gradient (fun x : ℝ³ => ⟪a, x⟫_ℝ) r⟫_ℝ) =
      (Metric.closedBall a 1).indicator fun r => ⟪a, r⟫_ℝ := by
    funext r
    rw [gradient_inner_left, real_inner_comm]
    by_cases hr : r ∈ Metric.closedBall a 1 <;> simp [ballDensity, hr]
  have hLower : (Metric.closedBall a 1).indicator (fun _ => (2 : ℝ)) ≤
      (Metric.closedBall a 1).indicator fun r => ⟪a, r⟫_ℝ := by
    intro r
    by_cases hr : r ∈ Metric.closedBall a 1
    · simp only [Set.indicator_of_mem hr]
      have hdist : ‖r - a‖ ≤ 1 := by simpa [dist_eq_norm] using hr
      have hsplit : ⟪a, r⟫_ℝ = ‖a‖ ^ 2 + ⟪a, r - a⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
      have hcs : -(‖a‖ * ‖r - a‖) ≤ ⟪a, r - a⟫_ℝ := by
        have := abs_real_inner_le_norm a (r - a)
        linarith [neg_abs_le ⟪a, r - a⟫_ℝ]
      rw [hsplit, ha] at *
      nlinarith
    · simp [Set.indicator_of_notMem hr]
  have hInt : Integrable ((Metric.closedBall a 1).indicator fun r => ⟪a, r⟫_ℝ) := by
    rw [integrable_indicator_iff hB]
    exact (continuous_const.inner continuous_id).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hVol : 0 < (volume (Metric.closedBall a 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume a one_pos).ne'
      (measure_closedBall_lt_top).ne
  have hConst : Integrable ((Metric.closedBall a 1).indicator fun _ => (2 : ℝ)) := by
    rw [integrable_indicator_iff hB]
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have hMono := integral_mono hConst hInt hLower
  rw [integral_indicator_const _ hB] at hMono
  rw [potentialVirial, hEq]
  have h2 : 0 < volume.real (Metric.closedBall a 1) • (2 : ℝ) := by
    rw [measureReal_def, smul_eq_mul]; positivity
  exact lt_of_lt_of_le h2 hMono

end Coelestis.DFT
