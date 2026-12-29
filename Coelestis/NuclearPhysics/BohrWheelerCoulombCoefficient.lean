import Coelestis.NuclearPhysics.BohrWheelerSurfaceArea
import Coelestis.NuclearPhysics.BohrWheelerCoulombEnergy

/-!
# NP-16 · Coulomb coefficient of the Bohr–Wheeler quadrupole deformation

`bohrWheeler_quadrupole_coulomb_coefficient`: the Coulomb self-energy of the incompressible
quadrupole drop `r < R₀ λ (1 + α P₂(cos θ))` satisfies `(E_C(α) − E_C)/α² → −(1/5) E_C` as
`α → 0`: the Coulomb half of the Bohr–Wheeler fission condition. Only the leading coefficient
is proved; no rate for the `o(α²)` remainder is claimed.

Proof outline (steps 1 and 2 are tools, then steps 3 and 4):

* **Spherical coordinates in `ℝ³`** with the azimuth, through Mathlib's
  `homeomorphUnitSphereProd` and `Measure.toSphere`: `sphereMeasure` is the surface measure of
  the unit sphere (total mass `4π`, `sphereMeasure_univ`), and
  `lintegral_eq_sphereMeasure_radial`: `∫ f = ∫_{S²} ∫₀^∞ r² f(rω) dr dσ(ω)`.
* **Archimedes' hat-box theorem** (`sphereMeasure_map_coord`, `lintegral_sphereMeasure_coord`,
  `integral_sphereMeasure_coord`): the first coordinate of `ω ∈ S²` is uniformly distributed on
  `(−1, 1)` with density `2π`.
* **Rotation invariance** of `sphereMeasure` under every linear isometry
  (`sphereMeasure_map_isometry`), and the distance-kernel reduction
  `lintegral_sphereMeasure_dist`.
* **Funk–Hecke eigenvalue of `P₂`** for the Coulomb kernel (`funkHecke_legendreP2`):
  `∫_{S²} P₂(η₁)/|ω − η| dσ(η) = (4π/5) P₂(ω₁)`; hence the self-interaction of the `P₂` surface
  layer, `∫∫ P₂(ω₁)P₂(η₁)/|ω − η| = 16π²/25` (`integral_sphereMeasure_legendreP2_coulomb`).
* **Step 4: scaling and incompressibility** (`coulombSelfEnergy_smul`: `E(cD) = c⁵E(D)`;
  `bohrWheeler_coulomb_coefficient_of_unit_drop`): the stated coefficient follows from the
  unnormalized unit-drop expansion `E(D_α) = E(B₁)(1 + (4/5)α² + o(α²))`,
  `D_α = {r < 1 + α P₂(cos θ)}`.
* **Step 3: the unit-drop expansion** (private `bwc_unit`). Write `1_{D_α} = 1_{B₁} + δ_α`;
  then `E(D_α) = E(B₁) + ⟨δ_α, φ_B⟩ + ½⟨δ_α, Kδ_α⟩` (one Fubini on `ℝ³ × ℝ³`; potentials of
  weights bounded by `χ_{B₂}` are bounded by the shell theorem). With `φ_B` the ball potential
  (`uniformBall_potential_inside/outside`) and spherical coordinates, `⟨δ_α, φ_B⟩` is an explicit
  radial polynomial plus a cubic remainder, so `⟨δ_α, φ_B⟩/α² → (2π/3)(4π/5) = 8π²/15`
  (Archimedes, `∫P₂ = 0`). Rescaling both radial shells to `[0, 1]` writes
  `⟨δ_α, Kδ_α⟩/α²` as a fourfold integral whose integrand is dominated by `(9/2)/|ω − η|`, since
  `|aω − bη| ≥ |ω − η|/2` for radii `a, b ∈ [1/2, 3/2]`; three nested dominated-convergence steps
  and Funk–Hecke give the limit `16π²/25`. The sum is `8π²/15 + 8π²/25 = (4/5)E(B₁)`.

Setting: `EuclideanSpace ℝ (Fin 3)`, Lebesgue measure, unit charge density, Gaussian units;
symmetry axis = first coordinate. Catalogue: NP-16 (Coulomb half). Written by Claude Opus 5.5
medium. Uses the spherical-coordinate helper `aer_lintegral_spherical` of
`AMOPhysics/HeliumElectronRepulsion`, made public by `HeliumElectronRepulsion-public.patch`.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Set Real Filter Coelestis.AMOPhysics
open scoped ENNReal InnerProductSpace Topology Pointwise

/-- The quadrupole-deformed liquid drop: the points with `|x| < R(θ)`, where
`R(θ) = R₀ λ (1 + α P₂(cos θ))` (`quadrupoleShape`) and `θ = arccos (x₁/|x|)` is the polar angle
from the first coordinate axis. -/
def quadrupoleDrop (R₀ scale α : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ < quadrupoleShape R₀ scale α (Real.arccos (x 0 / ‖x‖))}

/-- The surface measure of the unit sphere of `ℝ³` (total mass `4π`), as a measure on `ℝ³`. -/
noncomputable def sphereMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val

private theorem bwc_embed :
    MeasurableEmbedding (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) :=
  MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet

private theorem bwc_lintegral_sphere (G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ ω, G ω ∂sphereMeasure =
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, G ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  bwc_embed.lintegral_map G

/-- **Spherical coordinates in `ℝ³`.** `∫ f = ∫_{S²} ∫₀^∞ r² f(rω) dr dσ(ω)`. -/
theorem lintegral_eq_sphereMeasure_radial (f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • ω)) ∂sphereMeasure := by
  have h1 : ∫⁻ x, f x = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), f x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
  have hfm : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ) =>
      f ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))) := hf.comp (by fun_prop)
  have h2 := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p => f ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))))
  simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe] at h2
  have h3 : ∀ a : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
      ‖(a : EuclideanSpace ℝ (Fin 3))‖ • ‖(a : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
        (a : EuclideanSpace ℝ (Fin 3)) = a := by
    intro a
    have : ‖(a : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := norm_ne_zero_iff.2 a.2
    rw [smul_smul, mul_inv_cancel₀ this, one_smul]
  simp only [h3] at h2
  rw [h1, h2, lintegral_prod _ hfm.aemeasurable, bwc_lintegral_sphere]
  refine lintegral_congr fun ω => ?_
  dsimp only
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 by simp]
  have hg : Measurable fun r : Ioi (0 : ℝ) => f ((r : ℝ) • (ω : EuclideanSpace ℝ (Fin 3))) :=
    hf.comp (by fun_prop)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ 2) * f (r • (ω : EuclideanSpace ℝ (Fin 3))))

private theorem bwc_lintegral_sq_Ioo :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ 2) (Ioo 0 1) :=
    (continuous_pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun r => sq_nonneg r), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

private theorem bwc_cos_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) * g (cos θ) = ∫⁻ u in Ioo (-1 : ℝ) 1, g u := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc (f := cos)
    (f' := fun θ => -sin θ) (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt) injOn_cos g
  rw [bijOn_cos.image_eq] at h
  rw [setLIntegral_congr Ioo_ae_eq_Icc, setLIntegral_congr Ioo_ae_eq_Icc, h]
  refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  rw [abs_neg, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]

private theorem bwc_norm_of_mem (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖(ω : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  simp

/-- A cone integral over the unit ball reduces to the sphere: `∫_{|x|<1} g(x/|x|) = (1/3) ∫ g dσ`. -/
private theorem bwc_cone (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) ‖x‖ * g (‖x‖⁻¹ • x) =
      ENNReal.ofReal (1 / 3) * ∫⁻ ω, g ω ∂sphereMeasure := by
  have hFm : Measurable fun x : EuclideanSpace ℝ (Fin 3) =>
      (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) ‖x‖ * g (‖x‖⁻¹ • x) :=
    ((measurable_const.indicator measurableSet_Iio).comp measurable_norm).mul
      (hg.comp (by fun_prop))
  rw [lintegral_eq_sphereMeasure_radial _ hFm, bwc_lintegral_sphere, bwc_lintegral_sphere, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  have hω := bwc_norm_of_mem ω
  have hin : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ((Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) ‖r • (ω : EuclideanSpace ℝ (Fin 3))‖ *
        g (‖r • (ω : EuclideanSpace ℝ (Fin 3))‖⁻¹ • r • (ω : EuclideanSpace ℝ (Fin 3)))) =
      (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ 2)) r * g ω := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hn : ‖r • (ω : EuclideanSpace ℝ (Fin 3))‖ = r := by
      rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr0.le]
    rw [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    by_cases h1 : r < 1
    · simp [h1]
    · simp [h1]
  rw [setLIntegral_congr_fun measurableSet_Ioi hin,
    lintegral_mul_const _ ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).indicator
      measurableSet_Iio),
    setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi, bwc_lintegral_sq_Ioo, mul_comm]

/-- **Archimedes' hat-box theorem (Lebesgue form).** For a measurable `g ≥ 0`,
`∫_{S²} g(ω₁) dσ = 2π ∫_{-1}^{1} g(u) du`. -/
theorem lintegral_sphereMeasure_coord (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (ω 0) ∂sphereMeasure = ENNReal.ofReal (2 * π) * ∫⁻ u in Ioo (-1 : ℝ) 1, g u := by
  have hc := bwc_cone (fun x => g (x 0)) (hg.comp (by fun_prop))
  have hs := aer_lintegral_spherical
    (fun z ρ => (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) ρ * g (ρ⁻¹ * z))
    (((measurable_const.indicator measurableSet_Iio).comp measurable_snd).mul
      (hg.comp (by fun_prop)))
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3), (‖x‖⁻¹ • x) 0 = ‖x‖⁻¹ * x 0 := fun x => by simp
  simp only [hx] at hc
  rw [hc] at hs
  have hin : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (r ^ 2 * sin θ) *
      ((Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) r * g (r⁻¹ * (r * cos θ))) =
      (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ 2)) r *
        ∫⁻ u in Ioo (-1 : ℝ) 1, g u := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [← bwc_cos_subst, ← lintegral_const_mul' _ _ (by
      by_cases h1 : r < 1 <;> simp [h1])]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
    have hc : r⁻¹ * (r * cos θ) = cos θ := by field_simp
    rw [hc, ENNReal.ofReal_mul (sq_nonneg r)]
    by_cases h1 : r < 1
    · simp [h1, mul_assoc]
    · simp [h1]
  rw [setLIntegral_congr_fun measurableSet_Ioi hin, lintegral_mul_const _
      ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).indicator
        measurableSet_Iio),
    setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi, bwc_lintegral_sq_Ioo] at hs
  have h3 : ENNReal.ofReal (1 / 3) ≠ 0 := by norm_num
  apply (ENNReal.mul_right_inj h3 ENNReal.ofReal_ne_top).1
  rw [hs]
  ring

/-- **Archimedes' hat-box theorem.** The first coordinate of a point of the unit sphere is
uniformly distributed: the image of the surface measure under `ω ↦ ω₁` is `2π` times Lebesgue
measure on `(-1, 1)`. -/
theorem sphereMeasure_map_coord :
    sphereMeasure.map (fun x : EuclideanSpace ℝ (Fin 3) => x 0) =
      ENNReal.ofReal (2 * π) • (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hs, ← lintegral_indicator_one (hs.preimage (by fun_prop))]
  exact lintegral_sphereMeasure_coord _ (measurable_const.indicator hs)

/-- The total surface measure of the unit sphere is `4π`. -/
theorem sphereMeasure_univ : sphereMeasure univ = ENNReal.ofReal (4 * π) := by
  have h := lintegral_sphereMeasure_coord (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo] at h
  rw [h, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

instance sphereMeasure_isFiniteMeasure : IsFiniteMeasure sphereMeasure := by
  unfold sphereMeasure
  infer_instance

theorem ae_sphereMeasure_norm : ∀ᵐ ω ∂sphereMeasure, ‖ω‖ = 1 := by
  rw [sphereMeasure, bwc_embed.ae_map_iff]
  exact Filter.Eventually.of_forall bwc_norm_of_mem

/-- **Rotation invariance of the surface measure (Lebesgue form).** -/
theorem lintegral_sphereMeasure_comp_isometry
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (L ω) ∂sphereMeasure = ∫⁻ ω, g ω ∂sphereMeasure := by
  have h1 := bwc_cone (fun x => g (L x)) (hg.comp L.continuous.measurable)
  have h2 := bwc_cone g hg
  set F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun x =>
    (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) ‖x‖ * g (‖x‖⁻¹ • x) with hF
  have h3 : ∫⁻ x, F (L x) = ∫⁻ x, F x :=
    L.measurePreserving.lintegral_comp_emb L.toHomeomorph.measurableEmbedding F
  have h4 : ∀ x, F (L x) = (Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) ‖x‖ *
      g (L (‖x‖⁻¹ • x)) := fun x => by
    simp only [hF, LinearIsometryEquiv.norm_map, map_smul]
  simp only [h4] at h3
  rw [h1, h2] at h3
  have h5 : ENNReal.ofReal (1 / 3) ≠ 0 := by norm_num
  exact (ENNReal.mul_right_inj h5 ENNReal.ofReal_ne_top).1 h3

/-- **Rotation invariance of the surface measure.** -/
theorem sphereMeasure_map_isometry
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    sphereMeasure.map L = sphereMeasure := by
  ext s hs
  rw [Measure.map_apply L.continuous.measurable hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hs.preimage L.continuous.measurable)]
  exact lintegral_sphereMeasure_comp_isometry L _ (measurable_const.indicator hs)

/-- **Archimedes' hat-box theorem (Bochner form, polar angle).** -/
theorem integral_sphereMeasure_coord (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, f (ω 0) ∂sphereMeasure = 2 * π * ∫ θ in (0 : ℝ)..π, sin θ * f (cos θ) := by
  rw [← integral_map (φ := fun x : EuclideanSpace ℝ (Fin 3) => x 0) (by fun_prop)
      hf.aestronglyMeasurable, sphereMeasure_map_coord, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  rw [← integral_Icc_eq_integral_Ioo, ← bijOn_cos.image_eq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt) injOn_cos,
    intervalIntegral.integral_of_le pi_pos.le, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
  simp [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)]

/-- **Rotation invariance of the surface measure (Bochner form).** -/
theorem integral_sphereMeasure_comp_isometry
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ ω, f (L ω) ∂sphereMeasure = ∫ ω, f ω ∂sphereMeasure :=
  (⟨L.continuous.measurable, sphereMeasure_map_isometry L⟩ :
    MeasurePreserving L sphereMeasure sphereMeasure).integral_comp
      L.toHomeomorph.measurableEmbedding f

/-! ### The Coulomb kernel on the sphere and the Funk–Hecke eigenvalue of `P₂` -/


private theorem bwc_coord (i : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) :
    η i = ⟪EuclideanSpace.single i (1 : ℝ), η⟫_ℝ := by
  simp [EuclideanSpace.inner_single_left]

private theorem bwc_norm_single (i : Fin 3) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

private theorem bwc_refl_adj (K : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪K.reflection x, y⟫_ℝ = ⟪x, K.reflection y⟫_ℝ := by
  conv_lhs => rw [← K.reflection_reflection y]
  exact K.reflection.inner_map_map x (K.reflection y)

private theorem bwc_norm_sq (η : EuclideanSpace ℝ (Fin 3)) :
    ‖η‖ ^ 2 = η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

private theorem bwc_dist_axis (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    ‖EuclideanSpace.single 0 (1 : ℝ) - η‖ = √(2 - 2 * η 0) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, bwc_norm_single, hη, ← bwc_coord]
  ring_nf

private theorem bwc_half (θ : ℝ) (hθ : θ ∈ Ioc 0 π) :
    sin θ * (1 / √(2 - 2 * cos θ)) = cos (θ / 2) := by
  have hs : 0 < sin (θ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
  have h1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  have h2 : 2 - 2 * cos θ = (2 * sin (θ / 2)) ^ 2 := by
    have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    rw [hc]
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  rw [h2, Real.sqrt_sq (by positivity), h1]
  field_simp

/-- The Coulomb kernel `1/|e − η|` is integrable on the unit sphere. -/
private theorem bwc_kernel_integrable :
    Integrable (fun η : EuclideanSpace ℝ (Fin 3) => 1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖)
      sphereMeasure := by
  set h : ℝ → ℝ := fun u => 1 / √(2 - 2 * u) with hh
  have hhm : Measurable h := by fun_prop
  have hI : IntegrableOn h (Icc (-1) 1) := by
    rw [← bijOn_cos.image_eq, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
      (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt) injOn_cos,
      integrableOn_Icc_iff_integrableOn_Ioc]
    refine ((continuous_cos.comp (continuous_id.div_const 2)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun θ hθ => ?_) measurableSet_Ioc
    simp only [Function.comp_apply, id, smul_eq_mul, abs_neg,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2), hh]
    exact (bwc_half θ hθ).symm
  have hmap : Integrable h (sphereMeasure.map fun x : EuclideanSpace ℝ (Fin 3) => x 0) := by
    rw [sphereMeasure_map_coord]
    exact (hI.mono_set Ioo_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have hc := (integrable_map_measure hhm.aestronglyMeasurable
    (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) => x 0) sphereMeasure)).1 hmap
  refine hc.congr ?_
  filter_upwards [ae_sphereMeasure_norm] with η hη
  simp [hh, bwc_dist_axis η hη]

private theorem bwc_kernel_mul_integrable (q : EuclideanSpace ℝ (Fin 3) → ℝ) (hq : Continuous q)
    (hb : ∀ η : EuclideanSpace ℝ (Fin 3), ‖η‖ = 1 → |q η| ≤ 1) :
    Integrable (fun η => q η * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖)) sphereMeasure :=
  bwc_kernel_integrable.bdd_mul hq.aestronglyMeasurable
    (ae_sphereMeasure_norm.mono fun η hη => by simpa [Real.norm_eq_abs] using hb η hη)

/-- Integrals of `g(η₁)/|e − η|` over the sphere, in half-angle form. -/
private theorem bwc_kernel_coord (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ η, g (η 0) * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure =
      2 * π * ∫ θ in (0 : ℝ)..π, g (cos θ) * cos (θ / 2) := by
  have h1 : (fun η : EuclideanSpace ℝ (Fin 3) =>
      g (η 0) * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖)) =ᵐ[sphereMeasure]
      fun η => (fun u => g u * (1 / √(2 - 2 * u))) (η 0) := by
    filter_upwards [ae_sphereMeasure_norm] with η hη
    simp [bwc_dist_axis η hη]
  rw [integral_congr_ae h1]
  refine (integral_sphereMeasure_coord (fun u => g u * (1 / √(2 - 2 * u)))
    (by fun_prop)).trans ?_
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
  rw [uIoc_of_le pi_pos.le] at hθ
  rw [← bwc_half θ hθ]
  ring

private theorem bwc_inner_coords (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

private theorem bwc_abs_coord_le (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (i : Fin 3) :
    |η i| ≤ 1 := by
  have h2 : η i ^ 2 ≤ ‖η‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have := Finset.single_le_sum (f := fun j => ‖η j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    simpa [sq_abs] using this
  rw [hη, one_pow] at h2
  exact (sq_le_one_iff_abs_le_one _).1 h2

/-- The monomials `ηᵢηⱼ/|e − η|` are integrable on the sphere. -/
private theorem bwc_mono_int (i j : Fin 3) :
    Integrable (fun η : EuclideanSpace ℝ (Fin 3) =>
      η i * η j * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖)) sphereMeasure :=
  bwc_kernel_mul_integrable (fun η => η i * η j) (by fun_prop) fun η hη => by
    rw [abs_mul]
    calc |η i| * |η j| ≤ 1 * 1 :=
          mul_le_mul (bwc_abs_coord_le η hη i) (bwc_abs_coord_le η hη j) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem bwc_refl_coord (K : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (i : Fin 3)
    (η : EuclideanSpace ℝ (Fin 3)) :
    K.reflection η i = ⟪K.reflection (EuclideanSpace.single i (1 : ℝ)), η⟫_ℝ := by
  rw [bwc_coord i (K.reflection η), ← bwc_refl_adj]

private theorem bwc_single_mem (i j : Fin 3) (hij : i ≠ j) :
    EuclideanSpace.single i (1 : ℝ) ∈ (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
  simp [hij]

private theorem bwc_kernel_inv (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : L (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ))
    (η : EuclideanSpace ℝ (Fin 3)) :
    ‖EuclideanSpace.single 0 (1 : ℝ) - L η‖ = ‖EuclideanSpace.single 0 (1 : ℝ) - η‖ := by
  conv_lhs => rw [← hL, ← map_sub, L.norm_map]

private theorem bwc_odd (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ∀ η, f (L η) = -f η) :
    ∫ η, f η ∂sphereMeasure = 0 := by
  have h := integral_sphereMeasure_comp_isometry L f
  simp only [hf, integral_neg] at h
  linarith

/-- Reflection in the plane orthogonal to the `j`-th axis, `j ≠ 0`. -/
private theorem bwc_flip (j : Fin 3) (hj : j ≠ 0) (η : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ.reflection η i = if i = j then -η i else η i := by
  rw [bwc_refl_coord]
  split_ifs with hij
  · subst hij
    rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left, ← bwc_coord]
  · rw [Submodule.reflection_mem_subspace_eq_self (bwc_single_mem i j hij), ← bwc_coord]

private theorem bwc_flip_axis (j : Fin 3) (hj : j ≠ 0) :
    (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ.reflection (EuclideanSpace.single 0 (1 : ℝ)) =
      EuclideanSpace.single 0 (1 : ℝ) :=
  Submodule.reflection_mem_subspace_eq_self (bwc_single_mem 0 j hj.symm)

private theorem bwc_J01 : ∫ η, η 0 * η 1 *
    (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure = 0 := by
  refine bwc_odd (ℝ ∙ EuclideanSpace.single 1 (1 : ℝ))ᗮ.reflection _ fun η => ?_
  rw [bwc_kernel_inv _ (bwc_flip_axis 1 (by decide)), bwc_flip 1 (by decide),
    bwc_flip 1 (by decide)]
  simp

private theorem bwc_J02 : ∫ η, η 0 * η 2 *
    (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure = 0 := by
  refine bwc_odd (ℝ ∙ EuclideanSpace.single 2 (1 : ℝ))ᗮ.reflection _ fun η => ?_
  rw [bwc_kernel_inv _ (bwc_flip_axis 2 (by decide)), bwc_flip 2 (by decide),
    bwc_flip 2 (by decide)]
  simp

private theorem bwc_J12 : ∫ η, η 1 * η 2 *
    (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure = 0 := by
  refine bwc_odd (ℝ ∙ EuclideanSpace.single 1 (1 : ℝ))ᗮ.reflection _ fun η => ?_
  rw [bwc_kernel_inv _ (bwc_flip_axis 1 (by decide)), bwc_flip 1 (by decide),
    bwc_flip 1 (by decide)]
  simp

private theorem bwc_J11_J22 : ∫ η, η 1 * η 1 *
    (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure =
    ∫ η, η 2 * η 2 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure := by
  set S := (ℝ ∙ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) -
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))ᗮ.reflection with hS
  have h12 : S (EuclideanSpace.single 1 (1 : ℝ)) = EuclideanSpace.single 2 (1 : ℝ) :=
    Submodule.reflection_sub (by rw [bwc_norm_single, bwc_norm_single])
  have h00 : S (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp
  have h := integral_sphereMeasure_comp_isometry S
    (fun η => η 1 * η 1 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only
  rw [bwc_kernel_inv _ h00, hS, bwc_refl_coord, ← hS, h12, ← bwc_coord]

/-! #### Half-angle integrals -/

private theorem bwc_T0 : ∫ θ in (0 : ℝ)..π, cos (θ / 2) = 2 := by
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun t => 2 * sin (t / 2)) (cos (θ / 2)) θ := by
    intro θ _
    have h : HasDerivAt (fun t => 2 * sin (t / 2)) (2 * (cos (θ / 2) * (1 / 2))) θ :=
      ((hasDerivAt_id θ).div_const 2).sin.const_mul 2
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_cos.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
  simp

private theorem bwc_T2 : ∫ θ in (0 : ℝ)..π, cos θ * cos θ * cos (θ / 2) = 14 / 15 := by
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt
      (fun t => 2 * (sin (t / 2) - 4 / 3 * sin (t / 2) ^ 3 + 4 / 5 * sin (t / 2) ^ 5))
      (cos θ * cos θ * cos (θ / 2)) θ := by
    intro θ _
    have hs : HasDerivAt (fun t => sin (t / 2)) (cos (θ / 2) * (1 / 2)) θ :=
      ((hasDerivAt_id θ).div_const 2).sin
    have := (((hs.sub ((hs.pow 3).const_mul (4 / 3))).add ((hs.pow 5).const_mul (4 / 5))).const_mul 2)
    convert this using 1
    have hc : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have : cos θ = cos (2 * (θ / 2)) := by ring_nf
      rw [this, cos_two_mul]
      nlinarith [sin_sq_add_cos_sq (θ / 2)]
    rw [hc]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [zero_div, sin_zero]
  rw [show π / 2 = π / 2 from rfl, sin_pi_div_two]
  norm_num

/-! #### The kernel integrals -/

private theorem bwc_B : ∫ η, (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure =
    4 * π := by
  have h := bwc_kernel_coord (fun _ => 1) continuous_const
  simp only [one_mul] at h
  rw [h, bwc_T0]
  ring

private theorem bwc_J00 : ∫ η, η 0 * η 0 *
    (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure = 28 * π / 15 := by
  have h := bwc_kernel_coord (fun u => u * u) (by fun_prop)
  rw [h, bwc_T2]
  ring

private theorem bwc_J11 : ∫ η, η 1 * η 1 *
    (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure = 16 * π / 15 := by
  have hsum : ∫ η, η 1 * η 1 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure +
      ∫ η, η 2 * η 2 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure =
      ∫ η, (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure -
        ∫ η, η 0 * η 0 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure := by
    rw [← integral_add (bwc_mono_int 1 1) (bwc_mono_int 2 2),
      ← integral_sub bwc_kernel_integrable (bwc_mono_int 0 0)]
    refine integral_congr_ae ?_
    filter_upwards [ae_sphereMeasure_norm] with η hη
    have h := bwc_norm_sq η
    rw [hη] at h
    have h' : η 1 * η 1 + η 2 * η 2 = 1 - η 0 * η 0 := by nlinarith
    calc η 1 * η 1 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) +
          η 2 * η 2 * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖)
        = (η 1 * η 1 + η 2 * η 2) * (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) := by ring
      _ = _ := by rw [h']; ring
  rw [← bwc_J11_J22, bwc_B, bwc_J00] at hsum
  linarith

private theorem bwc_int_add {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f sphereMeasure)
    (hg : Integrable g sphereMeasure) : Integrable (fun η => f η + g η) sphereMeasure :=
  hf.add hg

/-- **Funk–Hecke eigenvalue of `P₂` for the Coulomb kernel.** For a unit vector `ω`,
`∫_{S²} P₂(η₁)/|ω − η| dσ(η) = (4π/5) P₂(ω₁)`. -/
theorem funkHecke_legendreP2 (ω : EuclideanSpace ℝ (Fin 3)) (hω : ‖ω‖ = 1) :
    ∫ η, legendreP2 (η 0) / ‖ω - η‖ ∂sphereMeasure = 4 * π / 5 * legendreP2 (ω 0) := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ) with he
  set R := (ℝ ∙ (ω - e))ᗮ.reflection with hR
  have hRω : R ω = e := Submodule.reflection_sub (by rw [hω, he, bwc_norm_single])
  have hRe : R e = ω := by rw [← hRω, hR, Submodule.reflection_reflection]
  -- Step A: rotate `ω` onto the axis.
  have hA : ∫ η, legendreP2 (η 0) / ‖ω - η‖ ∂sphereMeasure =
      ∫ η, legendreP2 (⟪ω, η⟫_ℝ) * (1 / ‖e - η‖) ∂sphereMeasure := by
    rw [← integral_sphereMeasure_comp_isometry R]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have h1 : R η 0 = ⟪ω, η⟫_ℝ := by rw [hR, bwc_refl_coord, ← hR, ← he, hRe]
    have h2 : ‖ω - R η‖ = ‖e - η‖ := by
      conv_lhs => rw [← hRe, ← map_sub, R.norm_map]
    simp only [h1, h2]
    ring
  -- Step B: expand `P₂(⟨ω, η⟩)` in the coordinates of `η`.
  set a := ω 0
  set b := ω 1
  set c := ω 2
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have := bwc_norm_sq ω
    rw [hω] at this
    linarith
  set k : EuclideanSpace ℝ (Fin 3) → ℝ := fun η => 1 / ‖e - η‖ with hk
  have hexp : ∀ η : EuclideanSpace ℝ (Fin 3), legendreP2 (⟪ω, η⟫_ℝ) * k η =
      3 / 2 * (a ^ 2 * (η 0 * η 0 * k η) + b ^ 2 * (η 1 * η 1 * k η) +
        c ^ 2 * (η 2 * η 2 * k η) + 2 * a * b * (η 0 * η 1 * k η) +
        2 * a * c * (η 0 * η 2 * k η) + 2 * b * c * (η 1 * η 2 * k η)) - 1 / 2 * k η := by
    intro η
    rw [bwc_inner_coords, legendreP2]
    ring
  rw [hA]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  have I : ∀ i j : Fin 3, Integrable (fun η => η i * η j * k η) sphereMeasure :=
    fun i j => bwc_mono_int i j
  have IK : Integrable k sphereMeasure := bwc_kernel_integrable
  have i1 := (I 0 0).const_mul (a ^ 2)
  have i2 := (I 1 1).const_mul (b ^ 2)
  have i3 := (I 2 2).const_mul (c ^ 2)
  have i4 := (I 0 1).const_mul (2 * a * b)
  have i5 := (I 0 2).const_mul (2 * a * c)
  have i6 := (I 1 2).const_mul (2 * b * c)
  have s2 := bwc_int_add i1 i2
  have s3 := bwc_int_add s2 i3
  have s4 := bwc_int_add s3 i4
  have s5 := bwc_int_add s4 i5
  have s6 := bwc_int_add s5 i6
  rw [integral_sub (s6.const_mul (3 / 2)) (IK.const_mul (1 / 2)), integral_const_mul,
    integral_const_mul, integral_add s5 i6, integral_add s4 i5, integral_add s3 i4,
    integral_add s2 i3, integral_add i1 i2]
  simp only [integral_const_mul]
  simp only [hk]
  rw [bwc_J00, bwc_J11, ← bwc_J11_J22, bwc_J11, bwc_J01, bwc_J02, bwc_J12, bwc_B, legendreP2]
  have hb : b ^ 2 + c ^ 2 = 1 - a ^ 2 := by linarith
  linear_combination (3 / 2 * (16 * π / 15) : ℝ) * hb

/-- `∫_{S²} P₂(ω₁)² dσ = 4π/5`. -/
theorem integral_sphereMeasure_legendreP2_sq :
    ∫ ω, legendreP2 (ω 0) ^ 2 ∂sphereMeasure = 4 * π / 5 := by
  rw [integral_sphereMeasure_coord (fun u => legendreP2 u ^ 2) (by unfold legendreP2; fun_prop)]
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt
      (fun t => -((9 / 5 * cos t ^ 5 - 2 * cos t ^ 3 + cos t) / 4))
      (sin θ * legendreP2 (cos θ) ^ 2) θ := by
    intro θ _
    have hc := hasDerivAt_cos θ
    have := ((((hc.pow 5).const_mul (9 / 5)).sub ((hc.pow 3).const_mul 2)).add hc).div_const 4 |>.neg
    convert this using 1
    simp only [legendreP2]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; unfold legendreP2; fun_prop)]
  simp only [cos_pi, cos_zero]
  ring

/-- **Coulomb self-interaction of the `P₂` surface layer.**
`∫∫_{S²×S²} P₂(ω₁) P₂(η₁)/|ω − η| dσ dσ = (4π/5)² = 16π²/25`. -/
theorem integral_sphereMeasure_legendreP2_coulomb :
    ∫ ω, ∫ η, legendreP2 (ω 0) * legendreP2 (η 0) / ‖ω - η‖ ∂sphereMeasure ∂sphereMeasure =
      16 * π ^ 2 / 25 := by
  have h : (fun ω : EuclideanSpace ℝ (Fin 3) =>
      ∫ η, legendreP2 (ω 0) * legendreP2 (η 0) / ‖ω - η‖ ∂sphereMeasure) =ᵐ[sphereMeasure]
      fun ω => 4 * π / 5 * legendreP2 (ω 0) ^ 2 := by
    filter_upwards [ae_sphereMeasure_norm] with ω hω
    simp only [mul_div_assoc]
    rw [integral_const_mul, funkHecke_legendreP2 ω hω]
    ring
  rw [integral_congr_ae h, integral_const_mul, integral_sphereMeasure_legendreP2_sq]
  ring

/-- **Distance kernels on the sphere (Lebesgue form).** For a unit vector `ω` and a measurable
`h ≥ 0`, `∫_{S²} h(|ω − η|) dσ(η) = 2π ∫_{-1}^{1} h(√(2 − 2u)) du`. -/
theorem lintegral_sphereMeasure_dist (ω : EuclideanSpace ℝ (Fin 3)) (hω : ‖ω‖ = 1)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ η, h ‖ω - η‖ ∂sphereMeasure =
      ENNReal.ofReal (2 * π) * ∫⁻ u in Ioo (-1 : ℝ) 1, h √(2 - 2 * u) := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ) with he
  set R := (ℝ ∙ (ω - e))ᗮ.reflection with hR
  have hRω : R ω = e := Submodule.reflection_sub (by rw [hω, he, bwc_norm_single])
  have hRe : R e = ω := by rw [← hRω, hR, Submodule.reflection_reflection]
  have hm : Measurable fun η : EuclideanSpace ℝ (Fin 3) => h ‖ω - η‖ := hh.comp (by fun_prop)
  rw [← lintegral_sphereMeasure_comp_isometry R _ hm]
  have h1 : ∀ η, ‖ω - R η‖ = ‖e - η‖ := fun η => by
    conv_lhs => rw [← hRe, ← map_sub, R.norm_map]
  simp only [h1]
  have hm2 : Measurable fun u : ℝ => h √(2 - 2 * u) := hh.comp (by fun_prop)
  rw [← lintegral_sphereMeasure_coord _ hm2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sphereMeasure_norm] with η hη
  rw [he, bwc_dist_axis η hη]

/-! ### Scaling and the volume constraint (step 4) -/

/-- **Scaling of the Coulomb self-energy.** `E(c D) = c⁵ E(D)` for `c > 0`. -/
theorem coulombSelfEnergy_smul (c : ℝ) (hc : 0 < c) (D : Set (EuclideanSpace ℝ (Fin 3))) :
    coulombSelfEnergy (c • D) = c ^ 5 * coulombSelfEnergy D := by
  have hset : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ∫ x in c • D, f x = c ^ 3 * ∫ x in D, f (c • x) := by
    intro f
    rw [Measure.setIntegral_comp_smul_of_pos volume f D hc, finrank_euclideanSpace_fin,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hin : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∫ y in c • D, 1 / ‖c • x - y‖ = c ^ 2 * ∫ y in D, 1 / ‖x - y‖ := by
    intro x
    rw [hset]
    have h1 : ∀ y : EuclideanSpace ℝ (Fin 3), 1 / ‖c • x - c • y‖ = c⁻¹ * (1 / ‖x - y‖) := by
      intro y
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, one_div, one_div, mul_inv]
    simp_rw [h1]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    field_simp
  unfold coulombSelfEnergy
  rw [hset]
  simp_rw [hin]
  rw [integral_const_mul]
  ring

private theorem bwc_drop_smul (R₀ s α : ℝ) (hc : 0 < R₀ * s) :
    quadrupoleDrop R₀ s α = (R₀ * s) • quadrupoleDrop 1 1 α := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [quadrupoleDrop, mem_ofPred_eq, quadrupoleShape]
  have hn : ‖(R₀ * s)⁻¹ • x‖ = (R₀ * s)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  have hq : ((R₀ * s)⁻¹ • x) 0 / ‖(R₀ * s)⁻¹ • x‖ = x 0 / ‖x‖ := by
    rw [hn]
    simp only [PiLp.smul_apply, smul_eq_mul]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · field_simp
      exact mul_div_cancel_left₀ _ hc.ne'
  rw [hq, hn, inv_mul_lt_iff₀ hc, one_mul, one_mul]

private theorem bwc_ball_smul (R : ℝ) (hR : 0 < R) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R = R • Metric.ball 0 1 := by
  rw [smul_unitBall hR.ne', Real.norm_of_nonneg hR.le]

/-- **Reduction of NP-16's Coulomb coefficient to the unit drop.** If the energy of the
unnormalized unit drop `r < 1 + α P₂(cos θ)` satisfies `E(α) = E(0)(1 + (4/5)α² + o(α²))`, then
incompressibility (`hVol`) and the scaling `E(cD) = c⁵E(D)` give the Bohr–Wheeler coefficient
`(E_C(α) − E_C)/α² → −(1/5) E_C`. -/
theorem bohrWheeler_coulomb_coefficient_of_unit_drop (R₀ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3)
    (hUnit : Tendsto (fun α => (coulombSelfEnergy (quadrupoleDrop 1 1 α) -
        coulombSelfEnergy (Metric.ball 0 1)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (4 / 5 * coulombSelfEnergy (Metric.ball 0 1)))) :
    Tendsto (fun α => (coulombSelfEnergy (quadrupoleDrop R₀ (scale α) α) -
        coulombSelfEnergy (Metric.ball 0 R₀)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (-(1 / 5) * coulombSelfEnergy (Metric.ball 0 R₀))) := by
  set E1 := coulombSelfEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) with hE1
  set v : ℝ → ℝ := fun α => 1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3 with hv
  have hnear : ∀ᶠ α in 𝓝[≠] (0 : ℝ), |α| < 1 / 2 ∧ α ≠ 0 := by
    have h1 : ∀ᶠ α in 𝓝[≠] (0 : ℝ), |α| < 1 / 2 := by
      apply nhdsWithin_le_nhds
      have : Iio (1 / 2 : ℝ) ∈ 𝓝 |(0 : ℝ)| := by
        rw [abs_zero]; exact Iio_mem_nhds (by norm_num)
      exact continuous_abs.continuousAt.preimage_mem_nhds this
    filter_upwards [h1, self_mem_nhdsWithin] with α hα hne using ⟨hα, hne⟩
  have hvPos : ∀ α, |α| < 1 / 2 → 0 < v α := by
    intro α hα
    have h3 : |α ^ 3| ≤ 1 / 8 := by
      rw [abs_pow]
      have := abs_nonneg α
      have : |α| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ this hα.le 3
      linarith [this]
    simp only [hv]
    nlinarith [neg_abs_le (α ^ 3), sq_nonneg α]
  have hcube : ∀ α, |α| < 1 / 2 → scale α ^ 3 * v α = 1 := by
    intro α hα
    obtain ⟨_, hvol⟩ := hVol α hα
    rw [axisymmetricVolume_quadrupoleShape] at hvol
    have hR3 : 0 < R₀ ^ 3 := by positivity
    have : 4 * π / 3 * R₀ ^ 3 * (scale α ^ 3 * v α) = 4 * π / 3 * R₀ ^ 3 * 1 := by
      simp only [hv]; linear_combination hvol
    have hc : 4 * π / 3 * R₀ ^ 3 ≠ 0 := by positivity
    exact mul_left_cancel₀ hc this
  have hvT : Tendsto v (𝓝 0) (𝓝 1) := by
    have : Continuous v := by simp only [hv]; fun_prop
    simpa [hv] using this.tendsto 0
  have hlT : Tendsto scale (𝓝[≠] 0) (𝓝 1) := by
    have hinv : Tendsto (fun α => 1 / v α) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (hvT.mono_left nhdsWithin_le_nhds).inv₀ (by norm_num)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub : Tendsto (fun α => ‖1 / v α - 1‖) (𝓝[≠] 0) (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]; exact hinv
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsub
    filter_upwards [hnear] with α hα
    obtain ⟨hl, _⟩ := hVol α hα.1
    have hs := hvPos α hα.1
    have hc := hcube α hα.1
    have h1 : 1 / v α = scale α ^ 3 := by
      field_simp; linarith
    rw [h1, Real.norm_eq_abs, Real.norm_eq_abs]
    have hfac : scale α ^ 3 - 1 = (scale α - 1) * (scale α ^ 2 + scale α + 1) := by ring
    rw [hfac, abs_mul]
    have hpos : 1 ≤ |scale α ^ 2 + scale α + 1| := by
      rw [abs_of_pos (by positivity)]; nlinarith
    nlinarith [abs_nonneg (scale α - 1)]
  -- `(λ⁵ − 1)/α² → −1`
  have hS : Tendsto (fun α => (scale α ^ 5 - 1) / α ^ 2) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hlin : Tendsto (fun α : ℝ => -(3 / 5 + 2 / 35 * α)) (𝓝[≠] 0)
        (𝓝 (-(3 / 5 + 2 / 35 * 0))) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).neg.tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hvT' := hvT.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hfrac : Tendsto (fun α => (scale α ^ 4 + scale α ^ 3 + scale α ^ 2 + scale α + 1) /
        (scale α ^ 2 + scale α + 1)) (𝓝[≠] 0)
        (𝓝 ((1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1) / (1 ^ 2 + 1 + 1))) :=
      (((((hlT.pow 4).add (hlT.pow 3)).add (hlT.pow 2)).add hlT).add_const 1).div
        (((hlT.pow 2).add hlT).add_const 1) (by norm_num)
    have hlim := (hlin.div hvT' one_ne_zero).mul hfrac
    have hval : -(3 / 5 + 2 / 35 * (0 : ℝ)) / 1 * ((1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1) /
        (1 ^ 2 + 1 + 1)) = -1 := by norm_num
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hnear] with α hα
    have hs := hvPos α hα.1
    have hc := hcube α hα.1
    have hl := (hVol α hα.1).1
    have hq : scale α ^ 2 + scale α + 1 ≠ 0 := by positivity
    have h3 : scale α ^ 3 - 1 = -(α ^ 2 * (3 / 5 + 2 / 35 * α)) / v α := by
      rw [eq_div_iff hs.ne']
      simp only [hv] at hc ⊢
      linear_combination hc
    have h5 : scale α ^ 5 - 1 = (scale α ^ 3 - 1) *
        ((scale α ^ 4 + scale α ^ 3 + scale α ^ 2 + scale α + 1) / (scale α ^ 2 + scale α + 1)) := by
      field_simp
      ring
    rw [h5, h3]
    have hα0 : α ≠ 0 := hα.2
    simp only [Pi.div_apply]
    field_simp
  -- the explicit form near zero
  set Q : ℝ → ℝ := fun α => (coulombSelfEnergy (quadrupoleDrop 1 1 α) - E1) / α ^ 2 with hQ
  have hform : ∀ᶠ α in 𝓝[≠] (0 : ℝ),
      (coulombSelfEnergy (quadrupoleDrop R₀ (scale α) α) -
        coulombSelfEnergy (Metric.ball 0 R₀)) / α ^ 2 =
      R₀ ^ 5 * (scale α ^ 5 * Q α + E1 * ((scale α ^ 5 - 1) / α ^ 2)) := by
    filter_upwards [hnear] with α hα
    have hl := (hVol α hα.1).1
    rw [bwc_drop_smul R₀ (scale α) α (by positivity), coulombSelfEnergy_smul _ (by positivity),
      bwc_ball_smul R₀ hR₀, coulombSelfEnergy_smul _ hR₀]
    simp only [hQ, ← hE1]
    ring
  have hlim := tendsto_const_nhds (x := R₀ ^ 5).mul
    (((hlT.pow 5).mul hUnit).add (tendsto_const_nhds (x := E1).mul hS))
  have hval : R₀ ^ 5 * (1 ^ 5 * (4 / 5 * E1) + E1 * -1) =
      -(1 / 5) * coulombSelfEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₀) := by
    rw [bwc_ball_smul R₀ hR₀, coulombSelfEnergy_smul _ hR₀]
    ring
  rw [hval] at hlim
  exact hlim.congr' (hform.mono fun α h => h.symm)

/-! ### Step 3: the unit-drop expansion -/

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **Spherical coordinates in `ℝ³` (Bochner form).** For integrable `f`,
`∫ f = ∫_{S²} ∫₀^∞ r² f(rω) dr dσ(ω)`. -/
theorem integral_eq_sphereMeasure_radial (f : E3 → ℝ) (hf : Integrable f) :
    ∫ x, f x = ∫ ω, (∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • ω)) ∂sphereMeasure := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h3 : ∀ a : ({0}ᶜ : Set E3), ‖(a : E3)‖ • ‖(a : E3)‖⁻¹ • (a : E3) = a := by
    intro a
    have : ‖(a : E3)‖ ≠ 0 := norm_ne_zero_iff.2 a.2
    rw [smul_smul, mul_inv_cancel₀ this, one_smul]
  have h1 : ∫ x, f x = ∫ x : ({0}ᶜ : Set E3), f x ∂((volume : Measure E3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hint : Integrable (fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) =>
      f ((p.2 : ℝ) • (p.1 : E3)))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E3)).compl).1
      hf.integrableOn
    simp only [Function.comp_def, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, h3]
    simpa only [Function.comp_def] using this
  have h2 := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p => f ((p.2 : ℝ) • (p.1 : E3)))
  simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
    h3] at h2
  rw [h1, h2, integral_prod _ hint, sphereMeasure, bwc_embed.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [show Module.finrank ℝ E3 - 1 = 2 by simp, Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const 2).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => (r ^ 2).toNNReal • f (r • (ω : E3)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]

/-- The radial integral over a shell between `1` and `1 + t`, as a signed interval integral. -/
private theorem bwc_radial (t : ℝ) (ht : -1 < t) (h : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), ((Iio (1 + t)).indicator (fun _ => (1 : ℝ)) r -
      (Iio 1).indicator (fun _ => (1 : ℝ)) r) * h r = ∫ r in (1 : ℝ)..(1 + t), h r := by
  rcases le_or_gt 0 t with h0 | h0
  · have hpt : ∀ r ∈ Ioi (0 : ℝ), ((Iio (1 + t)).indicator (fun _ => (1 : ℝ)) r -
        (Iio 1).indicator (fun _ => (1 : ℝ)) r) * h r = (Ico 1 (1 + t)).indicator h r := by
      intro r _
      by_cases h1 : r < 1
      · have h2 : r < 1 + t := by linarith
        have h3 : r ∉ Ico 1 (1 + t) := fun hr => by linarith [hr.1]
        simp [indicator_of_mem, h1, h2, h3]
      · have h4 : (1 : ℝ) ≤ r := le_of_not_gt h1
        by_cases h2 : r < 1 + t
        · have h3 : r ∈ Ico 1 (1 + t) := ⟨h4, h2⟩
          simp [h1, h2, h3]
        · have h3 : r ∉ Ico 1 (1 + t) := fun hr => h2 hr.2
          simp [h1, h2, h3]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ico,
      inter_eq_right.2 (fun r (hr : r ∈ Ico 1 (1 + t)) =>
        (show (0 : ℝ) < r from lt_of_lt_of_le zero_lt_one hr.1)),
      intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioc]
  · have hpt : ∀ r ∈ Ioi (0 : ℝ), ((Iio (1 + t)).indicator (fun _ => (1 : ℝ)) r -
        (Iio 1).indicator (fun _ => (1 : ℝ)) r) * h r = -(Ico (1 + t) 1).indicator h r := by
      intro r _
      by_cases h2 : r < 1 + t
      · have h1 : r < 1 := by linarith
        have h3 : r ∉ Ico (1 + t) 1 := fun hr => by linarith [hr.1]
        simp [h1, h2, h3]
      · have h4 : 1 + t ≤ r := le_of_not_gt h2
        by_cases h1 : r < 1
        · have h3 : r ∈ Ico (1 + t) 1 := ⟨h4, h1⟩
          simp [h1, h2, h3]
        · have h3 : r ∉ Ico (1 + t) 1 := fun hr => h1 hr.2
          simp [h1, h2, h3]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_neg,
      setIntegral_indicator measurableSet_Ico,
      inter_eq_right.2 (fun r (hr : r ∈ Ico (1 + t) 1) => (show (0 : ℝ) < r by linarith [hr.1])),
      intervalIntegral.integral_symm, intervalIntegral.integral_of_le (by linarith),
      integral_Ico_eq_integral_Ioc]

/-- Rescaling the shell to `[0, 1]`: `∫₁^{1+t} h = t ∫₀¹ h(1 + τt) dτ`. -/
private theorem bwc_subst (t : ℝ) (h : ℝ → ℝ) :
    ∫ r in (1 : ℝ)..(1 + t), h r = t * ∫ τ in (0 : ℝ)..1, h (1 + τ * t) := by
  have := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (f := h) t 1
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at this
  rw [add_comm 1 t, ← this]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  ring_nf

/-! #### Weights and potentials -/

/-- The indicator weight `χ_S`. -/
private noncomputable def bwc_chi (S : Set E3) : E3 → ℝ := S.indicator (fun _ => 1)

/-- The potential `∫ w(y)/|x − y| dy` of a weight `w`. -/
private noncomputable def bwc_pot (w : E3 → ℝ) (x : E3) : ℝ := ∫ y, w y * (1 / ‖x - y‖)

/-- Admissible weights: measurable, `|w| ≤ 1`, supported in the ball of radius `2`. -/
private def bwc_weight (w : E3 → ℝ) : Prop :=
  Measurable w ∧ ∀ y, |w y| ≤ bwc_chi (Metric.ball 0 2) y

private theorem bwc_chi_nonneg (S : Set E3) (y : E3) : 0 ≤ bwc_chi S y :=
  indicator_nonneg (fun _ _ => zero_le_one) y

private theorem bwc_iadd {μ : Measure E3} {f g : E3 → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ :=
  hf.add hg

private theorem bwc_kmeas (x : E3) : Measurable fun y : E3 => 1 / ‖x - y‖ :=
  measurable_const.div (measurable_const.sub measurable_id).norm

private theorem bwc_shell_lintegral (x : E3) :
    ∫⁻ y, ENNReal.ofReal (bwc_chi (Metric.ball 0 2) y * (1 / ‖x - y‖)) ≤
      ENNReal.ofReal (8 * π) := by
  set f : ℝ → ℝ := (Iio (2 : ℝ)).indicator (fun _ => 1) with hf
  have hfm : Measurable f := measurable_const.indicator measurableSet_Iio
  have hf0 : ∀ r, 0 ≤ f r := fun r => indicator_nonneg (fun _ _ => zero_le_one) r
  have hpt : ∀ y : E3, bwc_chi (Metric.ball 0 2) y * (1 / ‖x - y‖) = f ‖y‖ / ‖x - y‖ := by
    intro y
    by_cases hy : ‖y‖ < 2
    · have hy' : y ∈ Metric.ball (0 : E3) 2 := by simpa using hy
      simp [bwc_chi, hf, hy, hy']
    · have hy' : y ∉ Metric.ball (0 : E3) 2 := by simpa using hy
      simp [bwc_chi, hf, hy, hy']
  simp only [hpt]
  rw [newton_shell_theorem f hfm hf0 x]
  have hle : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * f r / max ‖x‖ r) ≤
      ∫⁻ r in Ioi (0 : ℝ), (Iio (2 : ℝ)).indicator (fun r => ENNReal.ofReal r) r := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    by_cases h2 : r < 2
    · simp only [hf, indicator, mem_Iio, h2, ↓reduceIte, mul_one]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (lt_of_lt_of_le hr0 (le_max_right _ _))]
      nlinarith [le_max_right ‖x‖ r]
    · simp [hf, indicator, h2]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), (Iio (2 : ℝ)).indicator (fun r => ENNReal.ofReal r) r =
      ENNReal.ofReal 2 := by
    rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi]
    have hint : IntegrableOn (fun r : ℝ => r) (Ioo 0 2) :=
      continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => hr.1.le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
    norm_num
  calc ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * f r / max ‖x‖ r)
      ≤ ENNReal.ofReal (4 * π) * ENNReal.ofReal 2 := by rw [← h2]; gcongr
    _ = ENNReal.ofReal (8 * π) := by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

private theorem bwc_chi2_meas (x : E3) :
    Measurable fun y : E3 => bwc_chi (Metric.ball 0 2) y * (1 / ‖x - y‖) :=
  (measurable_const.indicator measurableSet_ball).mul (bwc_kmeas x)

private theorem bwc_chi2_int (x : E3) :
    Integrable fun y : E3 => bwc_chi (Metric.ball 0 2) y * (1 / ‖x - y‖) := by
  refine ⟨(bwc_chi2_meas x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
    mul_nonneg (bwc_chi_nonneg _ y) (by positivity))]
  exact (bwc_shell_lintegral x).trans_lt ENNReal.ofReal_lt_top

private theorem bwc_chi2_integral_le (x : E3) :
    ∫ y, bwc_chi (Metric.ball 0 2) y * (1 / ‖x - y‖) ≤ 8 * π := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y =>
    mul_nonneg (bwc_chi_nonneg _ y) (by positivity)) (bwc_chi2_meas x).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (bwc_shell_lintegral x)

private theorem bwc_weight_bound {w : E3 → ℝ} (hw : bwc_weight w) (x y : E3) :
    ‖w y * (1 / ‖x - y‖)‖ ≤ bwc_chi (Metric.ball 0 2) y * (1 / ‖x - y‖) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x - y‖)]
  exact mul_le_mul_of_nonneg_right (hw.2 y) (by positivity)

private theorem bwc_weight_int {w : E3 → ℝ} (hw : bwc_weight w) (x : E3) :
    Integrable fun y => w y * (1 / ‖x - y‖) :=
  (bwc_chi2_int x).mono' (hw.1.mul (bwc_kmeas x)).aestronglyMeasurable
    (Filter.Eventually.of_forall (bwc_weight_bound hw x))

private theorem bwc_pot_le {w : E3 → ℝ} (hw : bwc_weight w) (x : E3) : |bwc_pot w x| ≤ 8 * π := by
  rw [← Real.norm_eq_abs, bwc_pot]
  exact (norm_integral_le_of_norm_le (bwc_chi2_int x)
    (Filter.Eventually.of_forall (bwc_weight_bound hw x))).trans (bwc_chi2_integral_le x)

private theorem bwc_pot_meas {w : E3 → ℝ} (hw : Measurable w) : Measurable (bwc_pot w) := by
  have hm : Measurable fun p : E3 × E3 => w p.2 * (1 / ‖p.1 - p.2‖) :=
    (hw.comp measurable_snd).mul (measurable_const.div (measurable_fst.sub measurable_snd).norm)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem bwc_chi2_integrable :
    Integrable (bwc_chi (Metric.ball (0 : E3) 2)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).integrable_indicator
    measurableSet_ball

private theorem bwc_bil_int {v w : E3 → ℝ} (hv : bwc_weight v) (hw : bwc_weight w) :
    Integrable fun x => v x * bwc_pot w x := by
  refine (bwc_chi2_integrable.const_mul (8 * π)).mono'
    (hv.1.mul (bwc_pot_meas hw.1)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (8 * π)]
  exact mul_le_mul (hv.2 x) (bwc_pot_le hw x) (abs_nonneg _) (bwc_chi_nonneg _ x)

private theorem bwc_weight_abs {w : E3 → ℝ} (hw : bwc_weight w) : bwc_weight fun y => |w y| :=
  ⟨continuous_abs.measurable.comp hw.1, fun y => by rw [abs_abs]; exact hw.2 y⟩

private theorem bwc_bil_symm {v w : E3 → ℝ} (hv : bwc_weight v) (hw : bwc_weight w) :
    ∫ x, v x * bwc_pot w x = ∫ y, w y * bwc_pot v y := by
  have hmeas : Measurable (Function.uncurry fun x y : E3 => v x * (w y * (1 / ‖x - y‖))) :=
    show Measurable fun p : E3 × E3 => v p.1 * (w p.2 * (1 / ‖p.1 - p.2‖)) from (hv.1.comp measurable_fst).mul ((hw.1.comp measurable_snd).mul
      (measurable_const.div (measurable_fst.sub measurable_snd).norm))
  have hF : Integrable (Function.uncurry fun x y : E3 => v x * (w y * (1 / ‖x - y‖)))
      (volume.prod volume) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => (bwc_weight_int hw x).const_mul (v x), ?_⟩
    refine (bwc_bil_int (bwc_weight_abs hv) (bwc_weight_abs hw)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [bwc_pot, Function.uncurry_apply_pair]
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖x - y‖)]
  calc ∫ x, v x * bwc_pot w x = ∫ x, ∫ y, v x * (w y * (1 / ‖x - y‖)) := by
        congr 1; funext x; rw [bwc_pot, integral_const_mul]
    _ = ∫ y, ∫ x, v x * (w y * (1 / ‖x - y‖)) := integral_integral_swap hF
    _ = ∫ y, w y * bwc_pot v y := by
        congr 1; funext y; rw [bwc_pot, ← integral_const_mul]; congr 1; funext x
        rw [norm_sub_rev]; ring

private theorem bwc_energy_eq (S : Set E3) (hS : MeasurableSet S) :
    coulombSelfEnergy S = 1 / 2 * ∫ x, bwc_chi S x * bwc_pot (bwc_chi S) x := by
  have hin : ∀ x, ∫ y in S, 1 / ‖x - y‖ = bwc_pot (bwc_chi S) x := by
    intro x
    rw [bwc_pot, ← integral_indicator hS]
    congr 1
    funext y
    by_cases hy : y ∈ S <;> simp [bwc_chi, hy]
  unfold coulombSelfEnergy
  congr 1
  rw [← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, hin x]
    simp [bwc_chi, hx]
  · rw [indicator_of_notMem hx]
    simp [bwc_chi, hx]

private theorem bwc_chi_weight (S : Set E3) (hS : MeasurableSet S)
    (hS2 : S ⊆ Metric.ball 0 2) : bwc_weight (bwc_chi S) := by
  refine ⟨measurable_const.indicator hS, fun y => ?_⟩
  by_cases hy : y ∈ S
  · simp [bwc_chi, hy, hS2 hy]
  · simp only [bwc_chi, indicator_of_notMem hy, abs_zero]
    exact bwc_chi_nonneg _ y

private theorem bwc_delta_weight (D B : Set E3) (hD : MeasurableSet D) (hB : MeasurableSet B)
    (hD2 : D ⊆ Metric.ball 0 2) (hB2 : B ⊆ Metric.ball 0 2) :
    bwc_weight fun y => bwc_chi D y - bwc_chi B y := by
  refine ⟨(measurable_const.indicator hD).sub (measurable_const.indicator hB), fun y => ?_⟩
  by_cases h2 : y ∈ Metric.ball (0 : E3) 2
  · have : bwc_chi (Metric.ball (0 : E3) 2) y = 1 := by simp [bwc_chi, h2]
    rw [this]
    by_cases hy1 : y ∈ D <;> by_cases hy2 : y ∈ B <;> simp [bwc_chi, hy1, hy2]
  · have hy1 : y ∉ D := fun h => h2 (hD2 h)
    have hy2 : y ∉ B := fun h => h2 (hB2 h)
    simp [bwc_chi, hy1, hy2, h2]

/-- **Step 3a.** `E(D) = E(B) + ∫ δ·φ_B + ½ ∫ δ·φ_δ` with `δ = χ_D − χ_B`. -/
private theorem bwc_energy_split (D B : Set E3) (hD : MeasurableSet D) (hB : MeasurableSet B)
    (hD2 : D ⊆ Metric.ball 0 2) (hB2 : B ⊆ Metric.ball 0 2) :
    coulombSelfEnergy D = coulombSelfEnergy B +
      (∫ x, (bwc_chi D x - bwc_chi B x) * bwc_pot (bwc_chi B) x) +
      1 / 2 * ∫ x, (bwc_chi D x - bwc_chi B x) *
        bwc_pot (fun y => bwc_chi D y - bwc_chi B y) x := by
  set δ : E3 → ℝ := fun y => bwc_chi D y - bwc_chi B y with hδ
  have wB := bwc_chi_weight B hB hB2
  have wδ : bwc_weight δ := bwc_delta_weight D B hD hB hD2 hB2
  have hpot : ∀ x, bwc_pot (bwc_chi D) x = bwc_pot (bwc_chi B) x + bwc_pot δ x := by
    intro x
    simp only [bwc_pot]
    rw [← integral_add (bwc_weight_int wB x) (bwc_weight_int wδ x)]
    congr 1
    funext y
    simp only [hδ]
    ring
  have h1 : ∫ x, bwc_chi D x * bwc_pot (bwc_chi D) x =
      ∫ x, ((bwc_chi B x * bwc_pot (bwc_chi B) x + δ x * bwc_pot (bwc_chi B) x) +
        (bwc_chi B x * bwc_pot δ x + δ x * bwc_pot δ x)) := by
    congr 1
    funext x
    rw [hpot]
    simp only [hδ]
    ring
  rw [bwc_energy_eq D hD, bwc_energy_eq B hB, h1,
    integral_add (bwc_iadd (bwc_bil_int wB wB) (bwc_bil_int wδ wB))
      (bwc_iadd (bwc_bil_int wB wδ) (bwc_bil_int wδ wδ)),
    integral_add (bwc_bil_int wB wB) (bwc_bil_int wδ wB),
    integral_add (bwc_bil_int wB wδ) (bwc_bil_int wδ wδ), bwc_bil_symm wB wδ]
  simp only [hδ]
  ring

/-! #### The unit drop in polar coordinates -/

private theorem bwc_P_meas : Measurable fun ω : E3 => legendreP2 (ω 0) := by
  unfold legendreP2; fun_prop

private theorem bwc_P_abs (ω : E3) (hω : ‖ω‖ = 1) : |legendreP2 (ω 0)| ≤ 1 := by
  have h := abs_le.1 (bwc_abs_coord_le ω hω 0)
  unfold legendreP2
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

private theorem bwc_small (α p : ℝ) (hα : |α| ≤ 1 / 2) (hp : |p| ≤ 1) : |α * p| ≤ 1 / 2 := by
  rw [abs_mul]
  nlinarith [abs_nonneg α, abs_nonneg p]

private theorem bwc_ab (α τ p : ℝ) (hα : |α| ≤ 1 / 2) (hτ : τ ∈ Ioc (0 : ℝ) 1) (hp : |p| ≤ 1) :
    1 / 2 ≤ 1 + τ * (α * p) ∧ 1 + τ * (α * p) ≤ 3 / 2 := by
  have h := abs_le.1 (bwc_small α p hα hp)
  constructor <;> nlinarith [hτ.1, hτ.2, h.1, h.2]

private theorem bwc_mem_drop (α r : ℝ) (hr : 0 < r) (ω : E3) (hω : ‖ω‖ = 1) :
    r • ω ∈ quadrupoleDrop 1 1 α ↔ r < 1 + α * legendreP2 (ω 0) := by
  have hn : ‖r • ω‖ = r := by rw [norm_smul, hω, Real.norm_of_nonneg hr.le, mul_one]
  have hq : (r • ω) 0 / ‖r • ω‖ = ω 0 := by
    rw [hn]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ _ hr.ne'
  have hc : cos (arccos (ω 0)) = ω 0 := by
    have := abs_le.1 (bwc_abs_coord_le ω hω 0)
    exact cos_arccos this.1 this.2
  show ‖r • ω‖ < quadrupoleShape 1 1 α (arccos ((r • ω) 0 / ‖r • ω‖)) ↔ _
  rw [hq, quadrupoleShape, hc, hn, one_mul, one_mul]

private theorem bwc_delta_polar (α r : ℝ) (hr : 0 < r) (ω : E3) (hω : ‖ω‖ = 1) :
    bwc_chi (quadrupoleDrop 1 1 α) (r • ω) - bwc_chi (Metric.ball 0 1) (r • ω) =
      (Iio (1 + α * legendreP2 (ω 0))).indicator (fun _ => (1 : ℝ)) r -
        (Iio 1).indicator (fun _ => (1 : ℝ)) r := by
  have hn : ‖r • ω‖ = r := by rw [norm_smul, hω, Real.norm_of_nonneg hr.le, mul_one]
  have hm := bwc_mem_drop α r hr ω hω
  have hb : r • ω ∈ Metric.ball (0 : E3) 1 ↔ r ∈ Iio (1 : ℝ) := by
    rw [mem_ball_zero_iff, hn, mem_Iio]
  have h1 : bwc_chi (quadrupoleDrop 1 1 α) (r • ω) =
      (Iio (1 + α * legendreP2 (ω 0))).indicator (fun _ => (1 : ℝ)) r := by
    by_cases h : r < 1 + α * legendreP2 (ω 0)
    · rw [bwc_chi, indicator_of_mem (hm.2 h)]
      exact (indicator_of_mem (show r ∈ Iio (1 + α * legendreP2 (ω 0)) from h) (fun _ => (1 : ℝ))).symm
    · rw [bwc_chi, indicator_of_notMem (fun h' => h (hm.1 h'))]
      exact (indicator_of_notMem (show r ∉ Iio (1 + α * legendreP2 (ω 0)) from h) (fun _ => (1 : ℝ))).symm
  have h2 : bwc_chi (Metric.ball 0 1) (r • ω) = (Iio 1).indicator (fun _ => (1 : ℝ)) r := by
    by_cases h : r < 1
    · rw [bwc_chi, indicator_of_mem (hb.2 h)]
      exact (indicator_of_mem (show r ∈ Iio (1 : ℝ) from h) (fun _ => (1 : ℝ))).symm
    · rw [bwc_chi, indicator_of_notMem (fun h' => h (hb.1 h'))]
      exact (indicator_of_notMem (show r ∉ Iio (1 : ℝ) from h) (fun _ => (1 : ℝ))).symm
  rw [h1, h2]

private theorem bwc_drop_meas (α : ℝ) : MeasurableSet (quadrupoleDrop 1 1 α) := by
  have hS : Continuous (quadrupoleShape 1 1 α) := by
    unfold quadrupoleShape legendreP2; fun_prop
  have h1 : Measurable fun x : E3 => x 0 / ‖x‖ := by fun_prop
  exact measurableSet_lt measurable_norm ((hS.comp continuous_arccos).measurable.comp h1)

private theorem bwc_drop_sub (α : ℝ) (hα : |α| ≤ 1 / 2) :
    quadrupoleDrop 1 1 α ⊆ Metric.ball 0 2 := by
  intro x hx
  rw [mem_ball_zero_iff]
  have hx' : ‖x‖ < 1 * 1 * (1 + α * legendreP2 (cos (arccos (x 0 / ‖x‖)))) := hx
  have hc := abs_le.1 (abs_cos_le_one (arccos (x 0 / ‖x‖)))
  have hP : |legendreP2 (cos (arccos (x 0 / ‖x‖)))| ≤ 1 := by
    unfold legendreP2
    rw [abs_le]
    constructor <;> nlinarith [hc.1, hc.2]
  have := (abs_le.1 (bwc_small α _ hα hP)).2
  linarith

private theorem bwc_ball1_sub : Metric.ball (0 : E3) 1 ⊆ Metric.ball 0 2 :=
  Metric.ball_subset_ball (by norm_num)

/-- `∫ δ_α h = α ∫_{S²} P₂(η₁) ∫₀¹ (1 + τ t)² h((1 + τ t)η) dτ dσ`, `t = α P₂(η₁)`. -/
private theorem bwc_delta_integral (α : ℝ) (hα : |α| ≤ 1 / 2) (h : E3 → ℝ)
    (hint : Integrable fun y =>
      (bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y) * h y) :
    ∫ y, (bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y) * h y =
      ∫ η, α * legendreP2 (η 0) * (∫ τ in Ioc (0 : ℝ) 1, (1 + τ * (α * legendreP2 (η 0))) ^ 2 *
        h ((1 + τ * (α * legendreP2 (η 0))) • η)) ∂sphereMeasure := by
  rw [integral_eq_sphereMeasure_radial _ hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_sphereMeasure_norm] with η hη
  have ht1 : -1 < α * legendreP2 (η 0) := by
    have := abs_le.1 (bwc_small α _ hα (bwc_P_abs η hη))
    linarith [this.1]
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * ((bwc_chi (quadrupoleDrop 1 1 α) (r • η) -
      bwc_chi (Metric.ball 0 1) (r • η)) * h (r • η)) =
      ((Iio (1 + α * legendreP2 (η 0))).indicator (fun _ => (1 : ℝ)) r -
        (Iio 1).indicator (fun _ => (1 : ℝ)) r) * (r ^ 2 * h (r • η)) := by
    intro r hr
    rw [bwc_delta_polar α r hr η hη]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, bwc_radial _ ht1, bwc_subst,
    intervalIntegral.integral_of_le zero_le_one]

/-! #### Step 3b: the cross term with the ball potential -/

/-- The potential of the unit ball as a function of the radius. -/
private noncomputable def bwc_g (r : ℝ) : ℝ :=
  if r < 1 then 2 * π * (1 - r ^ 2 / 3) else 4 * π / 3 / r

private theorem bwc_potB (x : E3) : bwc_pot (bwc_chi (Metric.ball 0 1)) x = bwc_g ‖x‖ := by
  have h : bwc_pot (bwc_chi (Metric.ball 0 1)) x = ∫ y in Metric.ball (0 : E3) 1, 1 / ‖x - y‖ := by
    rw [bwc_pot, ← integral_indicator measurableSet_ball]
    congr 1
    funext y
    by_cases hy : y ∈ Metric.ball (0 : E3) 1 <;> simp [bwc_chi, hy]
  rw [h, bwc_g]
  split_ifs with hx
  · rw [uniformBall_potential_inside 1 one_pos x hx]; ring
  · rw [uniformBall_potential_outside 1 one_pos x (le_of_not_gt hx)]; ring

/-- The cubic remainder of the radial shell integral. -/
private noncomputable def bwc_R (t : ℝ) : ℝ :=
  if t < 0 then 2 * π * (-(t ^ 3) / 3 - t ^ 4 / 3 - t ^ 5 / 15) else 0

private theorem bwc_R_meas : Measurable bwc_R := by
  unfold bwc_R
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem bwc_G (t : ℝ) :
    ∫ r in (1 : ℝ)..(1 + t), r ^ 2 * bwc_g r = 4 * π / 3 * t + 2 * π / 3 * t ^ 2 + bwc_R t := by
  rcases le_or_gt 0 t with ht | ht
  · have hc : EqOn (fun r : ℝ => r ^ 2 * bwc_g r) (fun r => 4 * π / 3 * r) (uIcc 1 (1 + t)) := by
      intro r hr
      rw [uIcc_of_le (by linarith)] at hr
      have hr0 : r ≠ 0 := (show (0 : ℝ) < r by linarith [hr.1]).ne'
      simp only [bwc_g, show ¬r < 1 from not_lt.2 hr.1, ↓reduceIte]
      field_simp
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_id,
      bwc_R]
    simp only [show ¬t < 0 from not_lt.2 ht, ↓reduceIte]
    ring
  · have hc : EqOn (fun r : ℝ => r ^ 2 * bwc_g r) (fun r => 2 * π * (r ^ 2 - r ^ 4 / 3))
        (uIcc 1 (1 + t)) := by
      intro r hr
      rw [uIcc_of_ge (by linarith)] at hr
      simp only [bwc_g]
      split_ifs with h1
      · ring
      · have : r = 1 := le_antisymm hr.2 (not_lt.1 h1)
        subst this
        ring
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
        (((continuous_pow 4).div_const 3).intervalIntegrable _ _),
      intervalIntegral.integral_div, integral_pow, integral_pow, bwc_R]
    simp only [ht, ↓reduceIte]
    push_cast
    ring

private theorem bwc_R_le (t : ℝ) (ht : |t| ≤ 1) : |bwc_R t| ≤ 2 * π * |t| ^ 3 := by
  unfold bwc_R
  split_ifs with h
  · obtain ⟨s, rfl⟩ : ∃ s, t = -s := ⟨-t, by ring⟩
    have hs : 0 < s := by linarith
    have hs1 : s ≤ 1 := by rw [abs_neg, abs_of_pos hs] at ht; exact ht
    rw [abs_neg, abs_of_pos hs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h3 := pow_pos hs 3
    have h4 : s ^ 4 ≤ s ^ 3 := by nlinarith
    have h5 : s ^ 5 ≤ s ^ 3 := by nlinarith [pow_pos hs 4]
    rw [abs_le]
    constructor <;> nlinarith [pow_pos hs 4, pow_pos hs 5]
  · rw [abs_zero]; positivity

private theorem bwc_int_P : ∫ ω, legendreP2 (ω 0) ∂sphereMeasure = 0 := by
  rw [integral_sphereMeasure_coord legendreP2 (by unfold legendreP2; fun_prop)]
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun t => -((cos t ^ 3 - cos t) / 2))
      (sin θ * legendreP2 (cos θ)) θ := by
    intro θ _
    have hc := hasDerivAt_cos θ
    have := (((hc.pow 3).sub hc).div_const 2).neg
    convert this using 1
    simp only [legendreP2]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; unfold legendreP2; fun_prop)]
  simp only [cos_pi, cos_zero]
  ring

private theorem bwc_sphere_real : sphereMeasure.real univ = 4 * π := by
  rw [measureReal_def, sphereMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

private theorem bwc_P_int : Integrable (fun η : E3 => legendreP2 (η 0)) sphereMeasure :=
  Integrable.of_bound bwc_P_meas.aestronglyMeasurable 1 (by
    filter_upwards [ae_sphereMeasure_norm] with η hη
    rw [Real.norm_eq_abs]; exact bwc_P_abs η hη)

private theorem bwc_P2_int : Integrable (fun η : E3 => legendreP2 (η 0) ^ 2) sphereMeasure :=
  Integrable.of_bound (bwc_P_meas.pow_const 2).aestronglyMeasurable 1 (by
    filter_upwards [ae_sphereMeasure_norm] with η hη
    rw [Real.norm_eq_abs, abs_pow]
    have := bwc_P_abs η hη
    nlinarith [abs_nonneg (legendreP2 (η 0))])

private theorem bwc_R_bound (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ∀ᵐ η ∂sphereMeasure, ‖bwc_R (α * legendreP2 (η 0))‖ ≤ 2 * π * |α| ^ 3 := by
  filter_upwards [ae_sphereMeasure_norm] with η hη
  have hP := bwc_P_abs η hη
  have hs : |α * legendreP2 (η 0)| ≤ 1 := by
    have := bwc_small α _ hα hP; linarith
  rw [Real.norm_eq_abs]
  refine (bwc_R_le _ hs).trans ?_
  have h1 : |α * legendreP2 (η 0)| ≤ |α| := by
    rw [abs_mul]; nlinarith [abs_nonneg α]
  have := pow_le_pow_left₀ (abs_nonneg _) h1 3
  nlinarith [pi_pos]

private theorem bwc_R_int (α : ℝ) (hα : |α| ≤ 1 / 2) :
    Integrable (fun η : E3 => bwc_R (α * legendreP2 (η 0))) sphereMeasure :=
  Integrable.of_bound (bwc_R_meas.comp (measurable_const.mul bwc_P_meas)).aestronglyMeasurable
    _ (bwc_R_bound α hα)

private theorem bwc_A_eq (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ∫ y, (bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y) *
        bwc_pot (bwc_chi (Metric.ball 0 1)) y =
      8 * π ^ 2 / 15 * α ^ 2 + ∫ η, bwc_R (α * legendreP2 (η 0)) ∂sphereMeasure := by
  have wB := bwc_chi_weight _ measurableSet_ball bwc_ball1_sub
  have wδ := bwc_delta_weight _ _ (bwc_drop_meas α) measurableSet_ball (bwc_drop_sub α hα)
    bwc_ball1_sub
  rw [bwc_delta_integral α hα _ (bwc_bil_int wδ wB)]
  have hpt : ∀ᵐ η ∂sphereMeasure, α * legendreP2 (η 0) * ∫ τ in Ioc (0 : ℝ) 1,
      (1 + τ * (α * legendreP2 (η 0))) ^ 2 *
        bwc_pot (bwc_chi (Metric.ball 0 1)) ((1 + τ * (α * legendreP2 (η 0))) • η) =
      (4 * π / 3 * α) * legendreP2 (η 0) + (2 * π / 3 * α ^ 2) * legendreP2 (η 0) ^ 2 +
        bwc_R (α * legendreP2 (η 0)) := by
    filter_upwards [ae_sphereMeasure_norm] with η hη
    have hP := bwc_P_abs η hη
    have hc : ∀ τ ∈ Ioc (0 : ℝ) 1, (1 + τ * (α * legendreP2 (η 0))) ^ 2 *
        bwc_pot (bwc_chi (Metric.ball 0 1)) ((1 + τ * (α * legendreP2 (η 0))) • η) =
        (1 + τ * (α * legendreP2 (η 0))) ^ 2 * bwc_g (1 + τ * (α * legendreP2 (η 0))) := by
      intro τ hτ
      have hpos : 0 < 1 + τ * (α * legendreP2 (η 0)) := by
        linarith [(bwc_ab α τ _ hα hτ hP).1]
      rw [bwc_potB, norm_smul, hη, Real.norm_of_nonneg hpos.le, mul_one]
    have key : α * legendreP2 (η 0) * ∫ τ in Ioc (0 : ℝ) 1,
        (1 + τ * (α * legendreP2 (η 0))) ^ 2 *
          bwc_pot (bwc_chi (Metric.ball 0 1)) ((1 + τ * (α * legendreP2 (η 0))) • η) =
        ∫ r in (1 : ℝ)..(1 + α * legendreP2 (η 0)), r ^ 2 * bwc_g r := by
      rw [bwc_subst _ (fun r => r ^ 2 * bwc_g r), intervalIntegral.integral_of_le zero_le_one]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc hc
    rw [key, bwc_G]
    ring
  rw [integral_congr_ae hpt,
    integral_add (bwc_int_add (bwc_P_int.const_mul _) (bwc_P2_int.const_mul _)) (bwc_R_int α hα),
    integral_add (bwc_P_int.const_mul _) (bwc_P2_int.const_mul _), integral_const_mul,
    integral_const_mul, bwc_int_P, integral_sphereMeasure_legendreP2_sq]
  ring

private theorem bwc_ev_small : ∀ᶠ α in 𝓝[≠] (0 : ℝ), |α| ≤ 1 / 2 := by
  apply nhdsWithin_le_nhds
  have : Iic (1 / 2 : ℝ) ∈ 𝓝 |(0 : ℝ)| := by
    rw [abs_zero]; exact Iic_mem_nhds (by norm_num)
  exact continuous_abs.continuousAt.preimage_mem_nhds this

/-- **Step 3b.** `⟨δ_α, φ_B⟩/α² → (2π/3)(4π/5) = 8π²/15`. -/
private theorem bwc_A_lim :
    Tendsto (fun α : ℝ => (∫ y, (bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y) *
        bwc_pot (bwc_chi (Metric.ball 0 1)) y) / α ^ 2) (𝓝[≠] 0) (𝓝 (8 * π ^ 2 / 15)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun α : ℝ => 8 * π ^ 2 * |α|) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun α : ℝ => 8 * π ^ 2 * |α| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [bwc_ev_small, self_mem_nhdsWithin] with α hα hne
  have hne' : α ≠ 0 := hne
  rw [bwc_A_eq α hα]
  set X := ∫ η, bwc_R (α * legendreP2 (η 0)) ∂sphereMeasure with hX
  have hR : |X| ≤ 8 * π ^ 2 * |α| ^ 3 := by
    have := norm_integral_le_of_norm_le_const (bwc_R_bound α hα)
    rw [bwc_sphere_real, Real.norm_eq_abs] at this
    linarith
  have ha2 : 0 < α ^ 2 := by positivity
  have he : (8 * π ^ 2 / 15 * α ^ 2 + X) / α ^ 2 - 8 * π ^ 2 / 15 = X / α ^ 2 := by
    field_simp
    ring
  rw [Real.norm_eq_abs, he, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
  calc |X| ≤ 8 * π ^ 2 * |α| ^ 3 := hR
    _ = 8 * π ^ 2 * |α| * α ^ 2 := by rw [← sq_abs α]; ring

/-! #### Step 3c: the self-interaction of the shell -/

/-- The integrand of the nested shell integral. -/
private noncomputable def bwc_k (α : ℝ) (ω : E3) (τ : ℝ) (η : E3) (τ' : ℝ) : ℝ :=
  (1 + τ' * (α * legendreP2 (η 0))) ^ 2 *
    (1 / ‖(1 + τ * (α * legendreP2 (ω 0))) • ω - (1 + τ' * (α * legendreP2 (η 0))) • η‖)

private noncomputable def bwc_I4 (α : ℝ) (ω : E3) (τ : ℝ) (η : E3) : ℝ :=
  ∫ τ' in Ioc (0 : ℝ) 1, bwc_k α ω τ η τ'

private noncomputable def bwc_I3 (α : ℝ) (ω : E3) (τ : ℝ) : ℝ :=
  ∫ η, legendreP2 (η 0) * bwc_I4 α ω τ η ∂sphereMeasure

private noncomputable def bwc_I2 (α : ℝ) (ω : E3) : ℝ :=
  ∫ τ in Ioc (0 : ℝ) 1, (1 + τ * (α * legendreP2 (ω 0))) ^ 2 * bwc_I3 α ω τ

private noncomputable def bwc_O (α : ℝ) : ℝ :=
  ∫ ω, legendreP2 (ω 0) * bwc_I2 α ω ∂sphereMeasure

private theorem bwc_k_meas (α : ℝ) :
    Measurable fun q : (E3 × ℝ × E3) × ℝ => bwc_k α q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  unfold bwc_k legendreP2
  fun_prop

private theorem bwc_I4_meas (α : ℝ) :
    Measurable fun p : E3 × ℝ × E3 => bwc_I4 α p.1 p.2.1 p.2.2 :=
  (StronglyMeasurable.integral_prod_right'
    (f := fun q : (E3 × ℝ × E3) × ℝ => bwc_k α q.1.1 q.1.2.1 q.1.2.2 q.2)
    (ν := (volume : Measure ℝ).restrict (Ioc 0 1)) (bwc_k_meas α).stronglyMeasurable).measurable

private theorem bwc_I3_meas (α : ℝ) : Measurable fun p : E3 × ℝ => bwc_I3 α p.1 p.2 := by
  have hpair : Measurable fun q : (E3 × ℝ) × E3 => (q.1.1, q.1.2, q.2) := by fun_prop
  have h4 := (bwc_I4_meas α).comp hpair
  have hP := bwc_P_meas.comp (measurable_snd : Measurable (Prod.snd : (E3 × ℝ) × E3 → E3))
  have hs := StronglyMeasurable.integral_prod_right' (ν := sphereMeasure) (hP.mul h4).stronglyMeasurable
  exact hs.measurable

private theorem bwc_I2_meas (α : ℝ) : Measurable (bwc_I2 α) := by
  have hf : Measurable fun q : E3 × ℝ =>
      (1 + q.2 * (α * legendreP2 (q.1 0))) ^ 2 * bwc_I3 α q.1 q.2 :=
    ((measurable_const.add (measurable_snd.mul
      (measurable_const.mul (bwc_P_meas.comp measurable_fst)))).pow_const 2).mul (bwc_I3_meas α)
  exact (StronglyMeasurable.integral_prod_right'
    (f := fun q : E3 × ℝ => (1 + q.2 * (α * legendreP2 (q.1 0))) ^ 2 * bwc_I3 α q.1 q.2)
    (ν := (volume : Measure ℝ).restrict (Ioc 0 1)) hf.stronglyMeasurable).measurable

/-- Two points at radii in `[1/2, 3/2]` are at least half as far apart as their directions. -/
private theorem bwc_lower (a b : ℝ) (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (ω η : E3)
    (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1) : ‖ω - η‖ / 2 ≤ ‖a • ω - b • η‖ := by
  have hi : ⟪ω, η⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm ω η
    rw [hω, hη, mul_one] at this
    exact this
  have hab : 1 / 4 ≤ a * b := by nlinarith
  have key : (‖ω - η‖ / 2) ^ 2 ≤ ‖a • ω - b • η‖ ^ 2 := by
    rw [div_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, hω, hη, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hi), sq_nonneg (a - b)]
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [norm_nonneg (a • ω - b • η), norm_nonneg (ω - η)]

private theorem bwc_k_le (α : ℝ) (hα : |α| ≤ 1 / 2) (ω η : E3) (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1)
    (hne : ω ≠ η) (τ τ' : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) (hτ' : τ' ∈ Ioc (0 : ℝ) 1) :
    ‖bwc_k α ω τ η τ'‖ ≤ 9 / 2 * (1 / ‖ω - η‖) := by
  obtain ⟨ha1, ha2⟩ := bwc_ab α τ _ hα hτ (bwc_P_abs ω hω)
  obtain ⟨hb1, hb2⟩ := bwc_ab α τ' _ hα hτ' (bwc_P_abs η hη)
  have hd : 0 < ‖ω - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hl := bwc_lower _ _ ha1 hb1 ω η hω hη
  have h1 : 1 / ‖(1 + τ * (α * legendreP2 (ω 0))) • ω - (1 + τ' * (α * legendreP2 (η 0))) • η‖ ≤
      2 * (1 / ‖ω - η‖) := by
    calc _ ≤ 1 / (‖ω - η‖ / 2) := one_div_le_one_div_of_le (by positivity) hl
      _ = 2 * (1 / ‖ω - η‖) := by field_simp
  have hb : (1 + τ' * (α * legendreP2 (η 0))) ^ 2 ≤ 9 / 4 := by nlinarith
  rw [bwc_k, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity)]
  calc _ ≤ 9 / 4 * (2 * (1 / ‖ω - η‖)) := mul_le_mul hb h1 (by positivity) (by norm_num)
    _ = 9 / 2 * (1 / ‖ω - η‖) := by ring

private theorem bwc_k_lim (ω η : E3) (hne : ω ≠ η) (τ τ' : ℝ) :
    Tendsto (fun α => bwc_k α ω τ η τ') (𝓝[≠] 0) (𝓝 (1 / ‖ω - η‖)) := by
  have hN : Continuous fun α : ℝ => (1 + τ' * (α * legendreP2 (η 0))) ^ 2 := by fun_prop
  have hD : Continuous fun α : ℝ =>
      ‖(1 + τ * (α * legendreP2 (ω 0))) • ω - (1 + τ' * (α * legendreP2 (η 0))) • η‖ := by
    fun_prop
  have hD0 : ‖(1 + τ * (0 * legendreP2 (ω 0))) • ω - (1 + τ' * (0 * legendreP2 (η 0))) • η‖ ≠ 0 := by
    simpa [sub_eq_zero] using hne
  have h := ((hN.tendsto 0).mul ((tendsto_const_nhds (x := (1 : ℝ))).div (hD.tendsto 0)
    hD0)).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 : Tendsto (fun α => bwc_k α ω τ η τ') (𝓝[≠] 0)
      (𝓝 ((1 + τ' * (0 * legendreP2 (η 0))) ^ 2 * ((1 : ℝ) /
        ‖(1 + τ * (0 * legendreP2 (ω 0))) • ω - (1 + τ' * (0 * legendreP2 (η 0))) • η‖))) := h
  simpa using h2

private theorem bwc_Ioc_norm_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖f τ‖ ≤ C) :
    ‖∫ τ in Ioc (0 : ℝ) 1, f τ‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) measure_Ioc_lt_top h
  rwa [Real.volume_real_Ioc, show max ((1 : ℝ) - 0) 0 = 1 by norm_num, mul_one] at this

private theorem bwc_Ioc_const (c : ℝ) : ∫ _ in Ioc (0 : ℝ) 1, c = c := by
  rw [setIntegral_const, Real.volume_real_Ioc, show max ((1 : ℝ) - 0) 0 = 1 by norm_num,
    one_smul]

private theorem bwc_Ioc_int (c : ℝ) :
    Integrable (fun _ : ℝ => c) ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
  integrableOn_const measure_Ioc_lt_top.ne

private theorem bwc_I4_le (α : ℝ) (hα : |α| ≤ 1 / 2) (ω η : E3) (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1)
    (hne : ω ≠ η) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ‖bwc_I4 α ω τ η‖ ≤ 9 / 2 * (1 / ‖ω - η‖) :=
  bwc_Ioc_norm_le fun τ' hτ' => bwc_k_le α hα ω η hω hη hne τ τ' hτ hτ'

private theorem bwc_I4_lim (ω η : E3) (hω : ‖ω‖ = 1) (hη : ‖η‖ = 1) (hne : ω ≠ η) (τ : ℝ)
    (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun α => bwc_I4 α ω τ η) (𝓝[≠] 0) (𝓝 (1 / ‖ω - η‖)) := by
  have hlim : Tendsto (fun α => ∫ τ' in Ioc (0 : ℝ) 1, bwc_k α ω τ η τ') (𝓝[≠] 0)
      (𝓝 (∫ _ in Ioc (0 : ℝ) 1, 1 / ‖ω - η‖)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9 / 2 * (1 / ‖ω - η‖))
      ?_ ?_ (bwc_Ioc_int _) ?_
    · exact Eventually.of_forall fun α =>
        ((bwc_k_meas α).comp (measurable_prodMk_left (x := (ω, τ, η)))).aestronglyMeasurable
    · filter_upwards [bwc_ev_small] with α hα
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ' hτ'
      exact bwc_k_le α hα ω η hω hη hne τ τ' hτ hτ'
    · exact Eventually.of_forall fun τ' => bwc_k_lim ω η hne τ τ'
  rw [bwc_Ioc_const] at hlim
  exact hlim

/-- `σ`-almost every point differs from a given unit vector. -/
private theorem bwc_ae_ne (ω : E3) (hω : ‖ω‖ = 1) : ∀ᵐ η ∂sphereMeasure, η ≠ ω := by
  rw [ae_iff]
  have hset : {η : E3 | ¬η ≠ ω} = {ω} := by ext η; simp
  have hm : Measurable (({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton 0)
  have h := lintegral_sphereMeasure_dist ω hω _ hm
  have hL : ∫⁻ η, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) ‖ω - η‖ ∂sphereMeasure =
      sphereMeasure {ω} := by
    rw [← lintegral_indicator_one (measurableSet_singleton ω)]
    congr 1
    funext η
    by_cases hη : η = ω
    · subst hη; simp
    · have : ‖ω - η‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]; exact Ne.symm hη
      simp [hη, this]
  have hR : ∫⁻ u in Ioo (-1 : ℝ) 1, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) √(2 - 2 * u) =
      ∫⁻ _ in Ioo (-1 : ℝ) 1, 0 := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have : √(2 - 2 * u) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hu.2])).ne'
    simp [this]
  rw [hset, ← hL, h, hR, lintegral_zero, mul_zero]

private theorem bwc_kernel_lint (ω : E3) (hω : ‖ω‖ = 1) :
    ∫⁻ η, ENNReal.ofReal (1 / ‖ω - η‖) ∂sphereMeasure =
      ∫⁻ η, ENNReal.ofReal (1 / ‖EuclideanSpace.single 0 (1 : ℝ) - η‖) ∂sphereMeasure := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (1 / s) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
  rw [lintegral_sphereMeasure_dist ω hω _ hm,
    lintegral_sphereMeasure_dist _ (bwc_norm_single 0) _ hm]

private theorem bwc_kernel_int (ω : E3) (hω : ‖ω‖ = 1) :
    Integrable (fun η : E3 => 1 / ‖ω - η‖) sphereMeasure := by
  refine ⟨(measurable_const.div (measurable_const.sub measurable_id).norm).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun η => by positivity),
    bwc_kernel_lint ω hω]
  have h3 := bwc_kernel_integrable.2
  rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun η => by positivity)] at h3

private theorem bwc_kernel_val (ω : E3) (hω : ‖ω‖ = 1) :
    ∫ η, 1 / ‖ω - η‖ ∂sphereMeasure = 4 * π := by
  rw [← bwc_B, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun η => by positivity)
      (bwc_kernel_int ω hω).1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun η => by positivity)
      bwc_kernel_integrable.1, bwc_kernel_lint ω hω]

private theorem bwc_I3_bound (α : ℝ) (hα : |α| ≤ 1 / 2) (ω : E3) (hω : ‖ω‖ = 1) (τ : ℝ)
    (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ η ∂sphereMeasure, ‖legendreP2 (η 0) * bwc_I4 α ω τ η‖ ≤ 9 / 2 * (1 / ‖ω - η‖) := by
  filter_upwards [ae_sphereMeasure_norm, bwc_ae_ne ω hω] with η hη hne
  rw [norm_mul]
  have hP : ‖legendreP2 (η 0)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact bwc_P_abs η hη
  calc _ ≤ 1 * (9 / 2 * (1 / ‖ω - η‖)) :=
        mul_le_mul hP (bwc_I4_le α hα ω η hω hη (Ne.symm hne) τ hτ) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

private theorem bwc_I3_le (α : ℝ) (hα : |α| ≤ 1 / 2) (ω : E3) (hω : ‖ω‖ = 1) (τ : ℝ)
    (hτ : τ ∈ Ioc (0 : ℝ) 1) : ‖bwc_I3 α ω τ‖ ≤ 18 * π := by
  calc ‖bwc_I3 α ω τ‖ ≤ ∫ η, 9 / 2 * (1 / ‖ω - η‖) ∂sphereMeasure :=
        norm_integral_le_of_norm_le ((bwc_kernel_int ω hω).const_mul _)
          (bwc_I3_bound α hα ω hω τ hτ)
    _ = 18 * π := by rw [integral_const_mul, bwc_kernel_val ω hω]; ring

private theorem bwc_I3_lim (ω : E3) (hω : ‖ω‖ = 1) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun α => bwc_I3 α ω τ) (𝓝[≠] 0) (𝓝 (4 * π / 5 * legendreP2 (ω 0))) := by
  rw [← funkHecke_legendreP2 ω hω]
  have e : (fun η : E3 => legendreP2 (η 0) / ‖ω - η‖) =
      fun η => legendreP2 (η 0) * (1 / ‖ω - η‖) := by
    funext η; rw [mul_one_div]
  rw [e]
  show Tendsto (fun α => ∫ η, legendreP2 (η 0) * bwc_I4 α ω τ η ∂sphereMeasure) _ _
  have hpair : Measurable fun η : E3 => (ω, τ, η) := by fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun η => 9 / 2 * (1 / ‖ω - η‖))
    ?_ ?_ ((bwc_kernel_int ω hω).const_mul _) ?_
  · exact Eventually.of_forall fun α =>
      (bwc_P_meas.mul ((bwc_I4_meas α).comp hpair)).aestronglyMeasurable
  · filter_upwards [bwc_ev_small] with α hα
    exact bwc_I3_bound α hα ω hω τ hτ
  · filter_upwards [ae_sphereMeasure_norm, bwc_ae_ne ω hω] with η hη hne
    exact tendsto_const_nhds.mul (bwc_I4_lim ω η hω hη (Ne.symm hne) τ hτ)

private theorem bwc_I2_le (α : ℝ) (hα : |α| ≤ 1 / 2) (ω : E3) (hω : ‖ω‖ = 1) :
    ‖bwc_I2 α ω‖ ≤ 9 / 4 * (18 * π) := by
  refine bwc_Ioc_norm_le fun τ hτ => ?_
  obtain ⟨h1, h2⟩ := bwc_ab α τ _ hα hτ (bwc_P_abs ω hω)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (by nlinarith) (bwc_I3_le α hα ω hω τ hτ) (norm_nonneg _) (by norm_num)

private theorem bwc_I2_lim (ω : E3) (hω : ‖ω‖ = 1) :
    Tendsto (fun α => bwc_I2 α ω) (𝓝[≠] 0) (𝓝 (4 * π / 5 * legendreP2 (ω 0))) := by
  have hlim : Tendsto (fun α => ∫ τ in Ioc (0 : ℝ) 1,
      (1 + τ * (α * legendreP2 (ω 0))) ^ 2 * bwc_I3 α ω τ) (𝓝[≠] 0)
      (𝓝 (∫ _ in Ioc (0 : ℝ) 1, 1 * (4 * π / 5 * legendreP2 (ω 0)))) := by
    have hpair : Measurable fun τ : ℝ => (ω, τ) := measurable_prodMk_left
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9 / 4 * (18 * π))
      ?_ ?_ (bwc_Ioc_int _) ?_
    · exact Eventually.of_forall fun α => (((measurable_const.add (measurable_id.mul
        measurable_const)).pow_const 2).mul ((bwc_I3_meas α).comp hpair)).aestronglyMeasurable
    · filter_upwards [bwc_ev_small] with α hα
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      obtain ⟨h1, h2⟩ := bwc_ab α τ _ hα hτ (bwc_P_abs ω hω)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (by nlinarith) (bwc_I3_le α hα ω hω τ hτ) (norm_nonneg _) (by norm_num)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hc : Tendsto (fun α : ℝ => (1 + τ * (α * legendreP2 (ω 0))) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
        have : Continuous fun α : ℝ => (1 + τ * (α * legendreP2 (ω 0))) ^ 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hc.mul (bwc_I3_lim ω hω τ hτ)
  rw [one_mul, bwc_Ioc_const] at hlim
  exact hlim

/-- **Step 3c.** The rescaled shell self-interaction tends to `16π²/25`. -/
private theorem bwc_O_lim : Tendsto bwc_O (𝓝[≠] 0) (𝓝 (16 * π ^ 2 / 25)) := by
  have hval : ∫ ω, legendreP2 (ω 0) * (4 * π / 5 * legendreP2 (ω 0)) ∂sphereMeasure =
      16 * π ^ 2 / 25 := by
    have : (fun ω : E3 => legendreP2 (ω 0) * (4 * π / 5 * legendreP2 (ω 0))) =
        fun ω => 4 * π / 5 * legendreP2 (ω 0) ^ 2 := by
      funext ω; ring
    rw [this, integral_const_mul, integral_sphereMeasure_legendreP2_sq]
    ring
  rw [← hval]
  show Tendsto (fun α => ∫ ω, legendreP2 (ω 0) * bwc_I2 α ω ∂sphereMeasure) _ _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9 / 4 * (18 * π))
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun α => (bwc_P_meas.mul (bwc_I2_meas α)).aestronglyMeasurable
  · filter_upwards [bwc_ev_small] with α hα
    filter_upwards [ae_sphereMeasure_norm] with ω hω
    rw [norm_mul]
    have hP : ‖legendreP2 (ω 0)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact bwc_P_abs ω hω
    calc _ ≤ 1 * (9 / 4 * (18 * π)) :=
          mul_le_mul hP (bwc_I2_le α hα ω hω) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · filter_upwards [ae_sphereMeasure_norm] with ω hω
    exact tendsto_const_nhds.mul (bwc_I2_lim ω hω)

private theorem bwc_potδ_I3 (α : ℝ) (hα : |α| ≤ 1 / 2) (ω : E3) (τ : ℝ) :
    bwc_pot (fun y => bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y)
      ((1 + τ * (α * legendreP2 (ω 0))) • ω) = α * bwc_I3 α ω τ := by
  have wδ := bwc_delta_weight _ _ (bwc_drop_meas α) measurableSet_ball (bwc_drop_sub α hα)
    bwc_ball1_sub
  rw [bwc_pot, bwc_delta_integral α hα _ (bwc_weight_int wδ _), bwc_I3, ← integral_const_mul]
  congr 1
  funext η
  simp only [bwc_I4, bwc_k]
  ring

/-- `⟨δ_α, Kδ_α⟩ = α² O(α)`. -/
private theorem bwc_C_eq (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ∫ x, (bwc_chi (quadrupoleDrop 1 1 α) x - bwc_chi (Metric.ball 0 1) x) *
      bwc_pot (fun y => bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y) x =
      α ^ 2 * bwc_O α := by
  have wδ := bwc_delta_weight _ _ (bwc_drop_meas α) measurableSet_ball (bwc_drop_sub α hα)
    bwc_ball1_sub
  rw [bwc_delta_integral α hα _ (bwc_bil_int wδ wδ), bwc_O, ← integral_const_mul]
  congr 1
  funext ω
  have h1 : ∫ τ in Ioc (0 : ℝ) 1, (1 + τ * (α * legendreP2 (ω 0))) ^ 2 *
      bwc_pot (fun y => bwc_chi (quadrupoleDrop 1 1 α) y - bwc_chi (Metric.ball 0 1) y)
        ((1 + τ * (α * legendreP2 (ω 0))) • ω) = α * bwc_I2 α ω := by
    rw [bwc_I2, ← integral_const_mul]
    congr 1
    funext τ
    rw [bwc_potδ_I3 α hα ω τ]
    ring
  rw [h1]
  ring

/-! #### Step 3d: the unit-drop expansion -/

/-- **Unit-drop expansion.** `(E(D_α) − E(B₁))/α² → (4/5) E(B₁)`. -/
private theorem bwc_unit :
    Tendsto (fun α => (coulombSelfEnergy (quadrupoleDrop 1 1 α) -
        coulombSelfEnergy (Metric.ball 0 1)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (4 / 5 * coulombSelfEnergy (Metric.ball (0 : E3) 1))) := by
  have hlim := bwc_A_lim.add (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul bwc_O_lim)
  have hval : 8 * π ^ 2 / 15 + 1 / 2 * (16 * π ^ 2 / 25) =
      4 / 5 * coulombSelfEnergy (Metric.ball (0 : E3) 1) := by
    rw [coulombSelfEnergy_ball 1 one_pos]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [bwc_ev_small, self_mem_nhdsWithin] with α hα hne
  have hne' : α ≠ 0 := hne
  rw [bwc_energy_split _ _ (bwc_drop_meas α) measurableSet_ball (bwc_drop_sub α hα)
    bwc_ball1_sub, bwc_C_eq α hα]
  field_simp
  ring

/-- **NP-16, Coulomb half (Bohr–Wheeler).** For the incompressible quadrupole drop
`r < R₀ λ(α)(1 + α P₂(cos θ))`, `(E_C(α) − E_C(0))/α² → −(1/5) E_C(0)` as `α → 0`. -/
theorem bohrWheeler_quadrupole_coulomb_coefficient (R₀ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    Tendsto (fun α => (coulombSelfEnergy (quadrupoleDrop R₀ (scale α) α) -
        coulombSelfEnergy (Metric.ball 0 R₀)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (-(1 / 5) * coulombSelfEnergy (Metric.ball 0 R₀))) :=
  bohrWheeler_coulomb_coefficient_of_unit_drop R₀ hR₀ scale hVol bwc_unit

end Coelestis.NuclearPhysics
