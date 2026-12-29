import Coelestis.CondensedMatter.LandauGalileanBoost
import Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# CD-97 · Continuous quasiparticle kernels on the actual translated Fermi ball

In three dimensions, a collinear boost displaces the occupied ball by momentum `m*u`.
A raw axial kernel may depend continuously on the boost, radial momentum and
direction cosine. Spherical coordinates give the exact signed, Jacobian-weighted
change of occupied volume; angular normalization is by the solid angle `4π`.

Uniform continuity on a common compact band and the exact translated-ball geometry
give a uniform first-order remainder on all directions, for either sign of the boost.
Identifying the kernel trace on the unboosted Fermi surface removes the separate
zero-derivative shell-remainder hypothesis in the Galilean effective-mass argument.
The quasiparticle kernel, its Fermi-surface trace, and the two many-body Galilean
boost laws are physical model inputs. A microscopic derivation of those inputs is
outside the continuum occupation calculation.

Catalogue id: CD-97. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Coelestis.CondensedMatter

/-- Momentum space for the isotropic three-dimensional Fermi liquid. -/
abbrev LandauBoostMomentum := EuclideanSpace ℝ (Fin 3)

/-- The unit momentum axis for the collinear boost and quasiparticle. -/
def landauBoostAxis : LandauBoostMomentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Raw kernel expressed in Cartesian momentum coordinates; the angular coordinate is totalized
at zero, which is immaterial for the volume integral. -/
def landauCartesianBoostKernel (K : ℝ → ℝ → ℝ → ℝ) (u : ℝ)
    (q : LandauBoostMomentum) : ℝ := K u ‖q‖ (q 0 / ‖q‖)

/-- The actual occupied-volume change, with an angular factor 1/(4π). -/
def landauContinuumOccupationChange (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ((∫ q in Metric.closedBall ((m * u) • landauBoostAxis) pF, landauCartesianBoostKernel K u q) -
      (∫ q in Metric.closedBall (0 : LandauBoostMomentum) pF, landauCartesianBoostKernel K u q))

/-- The signed radial occupation change uses the physical radial Jacobian. -/
def landauContinuumRadialStrip (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (u x : ℝ) : ℝ :=
  ∫ r in pF..landauBoostRadius m pF x u, r ^ 2 * K u r x

private theorem landau_boost_axis_norm : ‖landauBoostAxis‖ = 1 := by
  simp [landauBoostAxis, PiLp.norm_single]

private theorem landau_boost_coord_norm_le (q : LandauBoostMomentum) : |q 0| ≤ ‖q‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q (0 : Fin 3)

private theorem landau_boost_unit_coord (q : LandauBoostMomentum) (hq : ‖q‖ = 1) :
    q 0 ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((landau_boost_coord_norm_le q).trans hq.le)

private theorem landau_boost_root_bounds (p d x : ℝ) (hp : 0 < p) (hd : |d| < p / 2)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    let R := Real.sqrt (p ^ 2 - d ^ 2 * (1 - x ^ 2))
    |d * x| < R ∧ R ≤ p ∧ p - R ≤ d ^ 2 / p := by
  let A := p ^ 2 - d ^ 2 * (1 - x ^ 2)
  let R := Real.sqrt A
  have hx2 : x ^ 2 ≤ 1 := by
    have h := abs_le.mpr hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)]
  have hdP : |d| < p := by linarith
  have hd2 : d ^ 2 < p ^ 2 := by
    rw [← sq_abs d, sq_lt_sq₀ (abs_nonneg d) hp.le]
    exact hdP
  have hA : 0 < A := by
    dsimp [A]
    nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg x)]
  have hR2 : R ^ 2 = A := Real.sq_sqrt hA.le
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hFirst : |d * x| < R := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hR, sq_abs, hR2]
    dsimp [A]
    nlinarith
  have hRP : R ≤ p := by
    rw [← sq_le_sq₀ hR hp.le, hR2]
    dsimp [A]
    exact sub_le_self _ (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hx2))
  have hProduct : (p - R) * (p + R) = d ^ 2 * (1 - x ^ 2) := by
    dsimp [A] at hR2
    nlinarith
  refine ⟨hFirst, hRP, (le_div_iff₀ hp).mpr ?_⟩
  calc
    (p - R) * p ≤ (p - R) * (p + R) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) (sub_nonneg.mpr hRP)
    _ = d ^ 2 * (1 - x ^ 2) := hProduct
    _ ≤ d ^ 2 := by nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg x)]

/-- The actual radial boundary, with a uniform quadratic remainder and a linear displacement
bound on all unit directions. -/
theorem landau_continuum_boost_geometry (m pF u : ℝ) (hpF : 0 < pF) (hu : |m * u| < pF / 2) :
    (∀ θ : LandauBoostMomentum, ‖θ‖ = 1 →
      ∀ r : ℝ, 0 ≤ r →
        (r • θ ∈ Metric.closedBall ((m * u) • landauBoostAxis) pF ↔
          r ≤ landauBoostRadius m pF (θ 0) u)) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1,
      0 < landauBoostRadius m pF x u ∧
      |landauBoostRadius m pF x u - pF - m * u * x| ≤ (m * u) ^ 2 / pF ∧
      |landauBoostRadius m pF x u - pF| ≤ 2 * |m * u| := by
  let d := m * u
  constructor
  · intro θ hθ r hr
    let x := θ 0
    let A := pF ^ 2 - d ^ 2 * (1 - x ^ 2)
    let R := Real.sqrt A
    have hx : x ∈ Icc (-1 : ℝ) 1 := landau_boost_unit_coord θ hθ
    have hR : |d * x| < R := (landau_boost_root_bounds pF d x hpF hu hx).1
    have hA : 0 ≤ A := by
      by_contra! h
      have hz : R = 0 := Real.sqrt_eq_zero_of_nonpos h.le
      rw [hz] at hR
      linarith [abs_nonneg (d * x)]
    have hR2 : R ^ 2 = A := Real.sq_sqrt hA
    have hDot : inner ℝ θ landauBoostAxis = x := by
      simp [landauBoostAxis, EuclideanSpace.inner_single_right, x]
    have hExpanded : ‖r • θ - d • landauBoostAxis‖ ^ 2 =
        r ^ 2 - 2 * r * (d * x) + d ^ 2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, hθ, landau_boost_axis_norm, mul_one, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hDot]
      ring
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hpF.le]
    change ‖r • θ - d • landauBoostAxis‖ ^ 2 ≤ pF ^ 2 ↔ r ≤ d * x + R
    rw [hExpanded]
    have hEquiv : r ^ 2 - 2 * r * (d * x) + d ^ 2 ≤ pF ^ 2 ↔
        (r - d * x) ^ 2 ≤ R ^ 2 := by
      rw [hR2]
      dsimp [A]
      constructor <;> intro h <;> nlinarith only [h]
    rw [hEquiv, ← sq_abs (r - d * x), sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), abs_le]
    constructor
    · intro h
      linarith [h.2]
    · intro h
      have hLower : d * x ≤ |d * x| := le_abs_self _
      exact ⟨by linarith, by linarith⟩
  · intro x hx
    let R := Real.sqrt (pF ^ 2 - d ^ 2 * (1 - x ^ 2))
    have hRoot : |d * x| < R ∧ R ≤ pF ∧ pF - R ≤ d ^ 2 / pF :=
      landau_boost_root_bounds pF d x hpF hu hx
    have hAbs : |d * x| ≤ |d| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg d) (abs_le.mpr hx)
    have hSquare : d ^ 2 / pF ≤ |d| := by
      apply (div_le_iff₀ hpF).2
      rw [← sq_abs d, pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith [show |d| < pF / 2 from hu]) (abs_nonneg d)
    change 0 < d * x + R ∧ |d * x + R - pF - d * x| ≤ d ^ 2 / pF ∧
      |d * x + R - pF| ≤ 2 * |d|
    have hDiff : |R - pF| ≤ d ^ 2 / pF := by
      rw [abs_of_nonpos (sub_nonpos.mpr hRoot.2.1), neg_sub]
      exact hRoot.2.2
    refine ⟨by linarith [neg_abs_le (d * x), hRoot.1], ?_, ?_⟩
    · rw [show d * x + R - pF - d * x = R - pF by ring]
      exact hDiff
    · rw [show d * x + R - pF = d * x + (R - pF) by ring]
      exact (abs_add_le _ _).trans (by linarith [hAbs, hDiff.trans hSquare])

private theorem landau_cartesian_kernel_measurable (K : ℝ → ℝ → ℝ → ℝ) (u : ℝ)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    Measurable (landauCartesianBoostKernel K u) := by
  have hCoord : Continuous (fun q : LandauBoostMomentum => q 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  have hMap : Measurable (fun q : LandauBoostMomentum => (u, ‖q‖, q 0 / ‖q‖)) :=
    measurable_const.prodMk (measurable_norm.prodMk (hCoord.measurable.div measurable_norm))
  change Measurable (fun q : LandauBoostMomentum => K u ‖q‖ (q 0 / ‖q‖))
  exact hK.measurable.comp hMap

private theorem landau_cartesian_boost_kernel_integrable_on_ball (K : ℝ → ℝ → ℝ → ℝ)
    (u pF : ℝ) (c : LandauBoostMomentum) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    IntegrableOn (landauCartesianBoostKernel K u) (Metric.closedBall c pF) := by
  let B := Metric.closedBall c pF
  let M := volume.restrict B
  let C := ({u} : Set ℝ) ×ˢ (Icc 0 (pF + ‖c‖) ×ˢ Icc (-1 : ℝ) 1)
  have hC : IsCompact C := isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn hK.continuousOn
  have hMass : (volume : Measure LandauBoostMomentum) B ≠ ⊤ :=
    (isCompact_closedBall c pF).measure_lt_top.ne
  let : IsFiniteMeasure M := isFiniteMeasure_restrict.2 hMass
  refine (integrable_const b : Integrable (fun _ : LandauBoostMomentum => b) M).mono'
    (landau_cartesian_kernel_measurable K u hK).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with q hq
  have hBall : ‖q - c‖ ≤ pF := by
    change q ∈ Metric.closedBall c pF at hq
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
  have hNorm : ‖q‖ ≤ pF + ‖c‖ := by
    calc
      ‖q‖ = ‖q - c + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hBall _)
  have hCoord : q 0 / ‖q‖ ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [abs_div, abs_of_nonneg (norm_nonneg q)]
      exact (div_le_one (norm_pos_iff.mpr hq0)).2 (landau_boost_coord_norm_le q)
  exact hb (u, ‖q‖, q 0 / ‖q‖) ⟨rfl, ⟨norm_nonneg _, hNorm⟩, hCoord⟩

private theorem landau_kernel_radial_ray (K : ℝ → ℝ → ℝ → ℝ) (u r : ℝ)
    (θ : LandauBoostMomentum) (hθ : ‖θ‖ = 1) (hr : 0 < r) :
    landauCartesianBoostKernel K u (r • θ) = K u r (θ 0) := by
  have hNorm : ‖r • θ‖ = r := by
    rw [norm_smul, hθ, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hAxis : (r • θ) 0 / r = θ 0 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  rw [landauCartesianBoostKernel, hNorm, hAxis]

private theorem landau_ball_axial_integral (K : ℝ → ℝ → ℝ → ℝ) (u pF : ℝ)
    (c : LandauBoostMomentum) (R : ℝ → ℝ) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2))
    (hRadius : ∀ θ : LandauBoostMomentum, ‖θ‖ = 1 → 0 ≤ R (θ 0) ∧
      ∀ r : ℝ, 0 < r → (r • θ ∈ Metric.closedBall c pF ↔ r ≤ R (θ 0))) :
    (∫ q in Metric.closedBall c pF, landauCartesianBoostKernel K u q) =
      ∫ θ, (∫ r in (0 : ℝ)..R (θ 0), r ^ 2 * K u r (θ 0)) ∂Coelestis.NuclearPhysics.sphereMeasure := by
  let B := Metric.closedBall c pF
  let f := landauCartesianBoostKernel K u
  have hInt : Integrable (B.indicator f) :=
    (landau_cartesian_boost_kernel_integrable_on_ball K u pF c hpF hK).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    Coelestis.NuclearPhysics.integral_eq_sphereMeasure_radial _ hInt]
  apply integral_congr_ae
  filter_upwards [Coelestis.NuclearPhysics.ae_sphereMeasure_norm] with θ hθ
  obtain ⟨hR, hOcc⟩ := hRadius θ hθ
  rw [intervalIntegral.integral_of_le hR]
  calc
    (∫ r in Ioi (0 : ℝ), r ^ 2 * B.indicator f (r • θ)) =
        ∫ r in Ioc (0 : ℝ) (R (θ 0)), r ^ 2 * B.indicator f (r • θ) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro r hr
      have hr0 : 0 < r := hr.1
      have hrR : ¬ r ≤ R (θ 0) := fun h => hr.2 ⟨hr0, h⟩
      rw [indicator_of_notMem (fun h => hrR ((hOcc r hr0).1 h)), mul_zero]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change r ^ 2 * B.indicator f (r • θ) = r ^ 2 * K u r (θ 0)
      rw [indicator_of_mem ((hOcc r hr.1).2 hr.2)]
      change r ^ 2 * landauCartesianBoostKernel K u (r • θ) = r ^ 2 * K u r (θ 0)
      rw [landau_kernel_radial_ray K u r θ hθ hr.1]

private theorem landau_axial_average_density (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ θ, f (θ 0) ∂Coelestis.NuclearPhysics.sphereMeasure) =
      (4 * Real.pi) * fermiSurfaceAverage f := by
  rw [← integral_map (φ := fun q : LandauBoostMomentum => q 0)
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable.aemeasurable hf.aestronglyMeasurable,
    Coelestis.NuclearPhysics.sphereMeasure_map_coord, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), fermiSurfaceAverage]
  ring

private theorem landau_radial_primitive_continuous (K : ℝ → ℝ → ℝ → ℝ)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) (u a : ℝ)
    (R : ℝ → ℝ) (hR : Continuous R) :
    Continuous (fun x => ∫ r in a..R x, r ^ 2 * K u r x) := by
  let F (x r : ℝ) := r ^ 2 * K u r x
  have hMap : Continuous (fun z : ℝ × ℝ => (u, z.2, z.1)) := by fun_prop
  have hRaw : Continuous (fun z : ℝ × ℝ => K u z.2 z.1) := by
    simpa only [Function.comp_def] using hK.comp hMap
  have hF : Continuous (Function.uncurry F) := (continuous_snd.pow 2).mul hRaw
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hR

private theorem landau_boost_radius_angle_continuous (m pF u : ℝ) :
    Continuous (fun x => landauBoostRadius m pF x u) := by
  unfold landauBoostRadius
  fun_prop

private theorem landau_radial_weight_continuous (K : ℝ → ℝ → ℝ → ℝ)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) (u x : ℝ) :
    Continuous (fun r => r ^ 2 * K u r x) := by
  have hMap : Continuous (fun r : ℝ => (u, r, x)) := by fun_prop
  have hRaw : Continuous (fun r => K u r x) := by
    simpa only [Function.comp_def] using hK.comp hMap
  exact (continuous_id.pow 2).mul hRaw

/-- Angular averaging of the signed radial strip gives the actual normalized occupied-volume
change for both positive and negative boosts. -/
theorem landau_continuum_occupation_eq_shell (m pF u : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hpF : 0 < pF) (hu : |m * u| < pF / 2)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    landauContinuumOccupationChange m pF K u =
      fermiSurfaceAverage (landauContinuumRadialStrip m pF K u) := by
  let R := fun x => landauBoostRadius m pF x u
  let F₁ (x : ℝ) := ∫ r in (0 : ℝ)..R x, r ^ 2 * K u r x
  let F₀ (x : ℝ) := ∫ r in (0 : ℝ)..pF, r ^ 2 * K u r x
  have hGeom := landau_continuum_boost_geometry m pF u hpF hu
  have h₁ := landau_ball_axial_integral K u pF ((m * u) • landauBoostAxis) R hpF hK
    (fun θ hθ => ⟨(hGeom.2 (θ 0) (landau_boost_unit_coord θ hθ)).1.le,
      fun r hr => hGeom.1 θ hθ r hr.le⟩)
  have h₀ := landau_ball_axial_integral K u pF (0 : LandauBoostMomentum) (fun _ => pF) hpF hK
    (fun θ hθ => ⟨hpF.le, fun r hr => by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, hθ, Real.norm_eq_abs, abs_of_pos hr]⟩)
  have hF₁ : Continuous F₁ :=
    landau_radial_primitive_continuous K hK u 0 R (landau_boost_radius_angle_continuous m pF u)
  have hF₀ : Continuous F₀ :=
    landau_radial_primitive_continuous K hK u 0 (fun _ => pF) continuous_const
  have hDifference (x : ℝ) : F₁ x - F₀ x = landauContinuumRadialStrip m pF K u x := by
    have h := landau_radial_weight_continuous K hK u x
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
      (h.intervalIntegrable 0 pF) (h.intervalIntegrable pF (R x))
    change F₀ x + landauContinuumRadialStrip m pF K u x = F₁ x at hAdd
    linarith
  unfold landauContinuumOccupationChange
  rw [h₁, h₀]
  change (1 / (4 * Real.pi)) *
    ((∫ θ, F₁ (θ 0) ∂Coelestis.NuclearPhysics.sphereMeasure) -
      ∫ θ, F₀ (θ 0) ∂Coelestis.NuclearPhysics.sphereMeasure) = _
  rw [landau_axial_average_density F₁ hF₁.measurable, landau_axial_average_density F₀ hF₀.measurable]
  have hAverage : fermiSurfaceAverage F₁ - fermiSurfaceAverage F₀ =
      fermiSurfaceAverage (landauContinuumRadialStrip m pF K u) := by
    unfold fermiSurfaceAverage
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (hF₁.intervalIntegrable _ _) (hF₀.intervalIntegrable _ _)]
    simp_rw [hDifference]
  rw [← mul_sub, hAverage]
  field_simp [Real.pi_ne_zero]

private theorem landau_eventually_abs_linear_lt (a b : ℝ) (hb : 0 < b) :
    ∀ᶠ u : ℝ in 𝓝 0, |a * u| < b := by
  have h : Continuous (fun u : ℝ => |a * u|) := by fun_prop
  have ht : Tendsto (fun u : ℝ => |a * u|) (𝓝 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun u : ℝ => |a * u|) (0 : ℝ) := h.continuousAt
    simpa using h0.tendsto
  exact ht.eventually (gt_mem_nhds hb)

private theorem landau_radial_distance_of_mem_uIoc {r p R : ℝ} (hr : r ∈ Ι p R) :
    |r - p| ≤ |R - p| := by
  rcases (mem_uIcc.mp (uIoc_subset_uIcc hr)) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),
      abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith [h.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),
      abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith [h.1]

/-- Uniform first-order radial strip estimate, including the depleted side of the Fermi ball. -/
theorem landau_continuum_shell_uniform_remainder (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hm : 0 < m) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Icc (-1 : ℝ) 1,
      |landauContinuumRadialStrip m pF K u x - u * (m * x * (pF ^ 2 * K 0 pF x))| ≤
        ε * |u| := by
  let W (z : ℝ × ℝ × ℝ) := z.2.1 ^ 2 * K z.1 z.2.1 z.2.2
  let C := Icc (-1 : ℝ) 1 ×ˢ (Icc 0 (2 * pF) ×ˢ Icc (-1 : ℝ) 1)
  have hW : Continuous W := ((continuous_fst.comp continuous_snd).pow 2).mul hK
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hW.continuousOn
  have hTrace (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ((0, pF, x) : ℝ × ℝ × ℝ) ∈ C :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨hpF.le, by linarith⟩, hx⟩
  have hM0 : 0 ≤ M := (norm_nonneg (W (0, pF, 0))).trans
    (hM (0, pF, 0) (hTrace 0 (by norm_num)))
  intro ε hε
  let η := ε / (4 * m)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨b, hb, hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous hW.continuousOn) η hη
  let G := m ^ 2 / pF * M
  have hG : 0 ≤ G := by dsimp [G]; positivity
  filter_upwards [landau_eventually_abs_linear_lt 1 1 (by norm_num),
    landau_eventually_abs_linear_lt m (pF / 2) (by positivity),
    landau_eventually_abs_linear_lt 1 b hb,
    landau_eventually_abs_linear_lt (2 * m) b hb,
    landau_eventually_abs_linear_lt G (ε / 2) (by positivity)] with u hu1 huF huB huShift huError
  intro x hx
  simp only [one_mul] at hu1 huB
  let R := landauBoostRadius m pF x u
  let w₀ := W (0, pF, x)
  have hGeom := (landau_continuum_boost_geometry m pF u hpF huF).2 x hx
  have hWidth : |R - pF| ≤ 2 * |m * u| := hGeom.2.2
  have hWidthB : |R - pF| < b := hWidth.trans_lt (by
    simpa [mul_assoc, abs_mul] using huShift)
  have hWidthF : |R - pF| < pF := hWidth.trans_lt (by linarith)
  have hRange (r : ℝ) (hr : r ∈ Ι pF R) : r ∈ Icc 0 (2 * pF) := by
    have hd := abs_lt.mp ((landau_radial_distance_of_mem_uIoc hr).trans_lt hWidthF)
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hLocal (r : ℝ) (hr : r ∈ Ι pF R) : ‖W (u, r, x) - w₀‖ ≤ η := by
    have hPoint : ((u, r, x) : ℝ × ℝ × ℝ) ∈ C := ⟨(abs_le.mp hu1.le), hRange r hr, hx⟩
    have hD : dist ((u, r, x) : ℝ × ℝ × ℝ) (0, pF, x) < b := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, max_lt_iff]
      exact ⟨huB, (landau_radial_distance_of_mem_uIoc hr).trans_lt hWidthB, hb⟩
    have hNear := hUniform (u, r, x) hPoint (0, pF, x) (hTrace x hx) hD
    rw [dist_eq_norm] at hNear
    exact hNear.le
  have hIntegral :
      |landauContinuumRadialStrip m pF K u x - (R - pF) * w₀| ≤ |R - pF| * η := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := pF) (b := R) (C := η) (f := fun r => W (u, r, x) - w₀) hLocal
    rw [intervalIntegral.integral_sub (μ := (volume : Measure ℝ))
      ((landau_radial_weight_continuous K hK u x).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at h
    simpa only [Real.norm_eq_abs, smul_eq_mul, W, R, landauContinuumRadialStrip, mul_comm η] using h
  have hLinear :
      |((R - pF) - m * u * x) * w₀| ≤ |u| * (|u| * G) := by
    have hMW := hM (0, pF, x) (hTrace x hx)
    have hAbsW : |w₀| ≤ M := by simpa only [Real.norm_eq_abs, w₀] using hMW
    rw [abs_mul]
    calc
      _ ≤ ((m * u) ^ 2 / pF) * M :=
        mul_le_mul hGeom.2.1 hAbsW (abs_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow, ← sq_abs u]; dsimp [G]; ring
  have hA : |R - pF| * η ≤ |u| * (ε / 2) := by
    calc
      _ ≤ (2 * |m * u|) * η := mul_le_mul_of_nonneg_right hWidth hη.le
      _ = _ := by
        rw [abs_mul, abs_of_pos hm]
        dsimp [η]
        field_simp [hm.ne']
        <;> ring
  have hB : |u| * (|u| * G) ≤ |u| * (ε / 2) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [abs_mul, abs_of_nonneg hG, mul_comm] using huError.le
  have hSplit : landauContinuumRadialStrip m pF K u x - u * (m * x * (pF ^ 2 * K 0 pF x)) =
      (landauContinuumRadialStrip m pF K u x - (R - pF) * w₀) +
        ((R - pF) - m * u * x) * w₀ := by dsimp [w₀, W]; ring
  rw [hSplit]
  exact (abs_add_le _ _).trans (by linarith [hIntegral.trans hA, hLinear.trans hB])

private theorem landau_surface_average_const_mul (a : ℝ) (f : ℝ → ℝ) :
    fermiSurfaceAverage (fun x => a * f x) = a * fermiSurfaceAverage f := by
  unfold fermiSurfaceAverage
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The derivative of the actual continuum interaction shell is its Fermi-surface moment. -/
theorem landau_continuum_occupation_derivative (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hm : 0 < m) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    HasDerivAt (landauContinuumOccupationChange m pF K)
      (fermiSurfaceAverage (fun x => m * x * (pF ^ 2 * K 0 pF x))) 0 := by
  let F := landauContinuumOccupationChange m pF K
  let L (x : ℝ) := m * x * (pF ^ 2 * K 0 pF x)
  have hF0 : F 0 = 0 := by simp [F, landauContinuumOccupationChange]
  have hL : Continuous L := by
    have hMap : Continuous (fun x : ℝ => ((0 : ℝ), pF, x)) := by fun_prop
    have hK₀ : Continuous (fun x => K 0 pF x) := by
      simpa only [Function.comp_def] using hK.comp hMap
    exact (continuous_const.mul continuous_id).mul (continuous_const.mul hK₀)
  change HasDerivAt F (fermiSurfaceAverage L) 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [landau_eventually_abs_linear_lt m (pF / 2) (by positivity),
    landau_continuum_shell_uniform_remainder m pF K hm hpF hK ε hε] with u hu hBound
  let S := landauContinuumRadialStrip m pF K u
  have hS : Continuous S :=
    landau_radial_primitive_continuous K hK u pF (fun x => landauBoostRadius m pF x u)
      (landau_boost_radius_angle_continuous m pF u)
  have hEq : F u = fermiSurfaceAverage S := landau_continuum_occupation_eq_shell m pF u K hpF hu hK
  have hAverage :
      fermiSurfaceAverage S - u * fermiSurfaceAverage L =
        (1 / 2) * ∫ x in (-1 : ℝ)..1, S x - u * L x := by
    rw [← landau_surface_average_const_mul]
    unfold fermiSurfaceAverage
    rw [← mul_sub, intervalIntegral.integral_sub (hS.intervalIntegrable _ _)
      ((hL.const_mul u).intervalIntegrable _ _)]
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 : ℝ)) (b := 1) (C := ε * |u|) (f := fun x => S x - u * L x) (fun x hx => by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simpa only [Real.norm_eq_abs, S, L] using hBound x ⟨hx.1.le, hx.2⟩)
  simp only [zero_add, hF0, sub_zero, smul_eq_mul, hEq, hAverage, norm_mul, Real.norm_eq_abs u]
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hInt (by norm_num)).trans_eq (by norm_num <;> ring)

/-- For the continuum axial interaction model, the kernel trace and the supplied Galilean
boost laws imply the effective-mass relation through the derived shell derivative. -/
theorem landau_effective_mass_from_continuum_boost (m mstar pF P offset : ℝ) (N : ℕ)
    (K : ℝ → ℝ → ℝ → ℝ) (Fs ε E Eadded : ℝ → ℝ)
    (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2))
    (hTrace : ∀ x ∈ Icc (-1 : ℝ) 1, pF ^ 2 * K 0 pF x = (pF / mstar) * Fs x)
    (hDispersion : HasDerivAt ε (pF / mstar) pF)
    (hBase : ∀ᶠ u in 𝓝 (0 : ℝ), E u = E 0 + P * u + (N : ℝ) * m / 2 * u ^ 2)
    (hAdded : ∀ᶠ u in 𝓝 (0 : ℝ),
      Eadded u = Eadded 0 + (P + pF) * u + ((N : ℝ) + 1) * m / 2 * u ^ 2)
    (hModel : ∀ᶠ u in 𝓝 (0 : ℝ), Eadded u - E u =
      offset + ε (pF + m * u) + landauContinuumOccupationChange m pF K u) :
    pF / m = pF / mstar + (pF / mstar) * fermiSurfaceAverage (fun x => Fs x * x) ∧
      mstar / m = 1 + landauF1 Fs / 3 := by
  let vF := pF / mstar
  let D := fermiSurfaceAverage (fun x => m * x * (pF ^ 2 * K 0 pF x))
  have hD : D = (vF * m) * fermiSurfaceAverage (fun x => Fs x * x) := by
    rw [← landau_surface_average_const_mul]
    unfold D fermiSurfaceAverage
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    change m * x * (pF ^ 2 * K 0 pF x) = vF * m * (Fs x * x)
    rw [hTrace x hx]
    dsimp [vF]
    ring
  have hShell (u : ℝ) : landauBoostShell m vF Fs u = u * D := by
    rw [hD]
    unfold landauBoostShell
    have hIntegrand : (fun x : ℝ => Fs x * (m * u * x)) =
        (fun x : ℝ => (m * u) * (Fs x * x)) := funext (fun _ => by ring)
    rw [hIntegrand, landau_surface_average_const_mul]
    ring
  have hLinear : HasDerivAt (landauBoostShell m vF Fs) D 0 := by
    rw [show landauBoostShell m vF Fs = fun u => u * D from funext hShell]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const D
  have hActual : HasDerivAt (landauContinuumOccupationChange m pF K) D 0 :=
    landau_continuum_occupation_derivative m pF K hm hpF hK
  have hRem : HasDerivAt (fun u => Eadded u - E u -
      (ε (pF + m * u) + landauBoostShell m vF Fs u)) 0 0 := by
    have h : HasDerivAt (fun u => offset +
        (landauContinuumOccupationChange m pF K u - landauBoostShell m vF Fs u)) 0 0 := by
      simpa only [sub_self, Pi.sub_def] using (hActual.sub hLinear).const_add offset
    apply h.congr_of_eventuallyEq
    filter_upwards [hModel] with u hu
    rw [hu]
    ring
  exact landau_effective_mass_from_boost m mstar pF P N Fs ε E Eadded hm hmstar hpF
    hDispersion hBase hAdded hRem

end Coelestis.CondensedMatter
