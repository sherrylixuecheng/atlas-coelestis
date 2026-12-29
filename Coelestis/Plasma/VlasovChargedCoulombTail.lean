import Coelestis.Plasma.VlasovCoulombFieldBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# PL-05 · Charged Coulomb tails and annular cutoff errors in three dimensions

For a monopole with potential `q/r` and field `q x/r³` outside a positive
radius, the potential-times-field product is not absolutely integrable
when `q ≠ 0`. The exterior squared field is integrable and its integral is
`4πq²/R`. Polar coordinates turn these into the integrability of `1/r`
and `1/r²`, respectively.

On the transition annulus `R < r < 2R`, a flux bounded by `A/r³`
paired with a cutoff derivative bounded by `B/R` has absolute integral
at most `4π log(2) AB/R`. This spatial estimate allows a nonintegrable
flux on the whole exterior. It does not construct a Vlasov solution,
identify the far field of nonspherical charge distributions, or prove
the full Vlasov–Poisson energy identity.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Metric

namespace Coelestis.Plasma

/-- Exterior monopole potential with the coefficient of `1/r` denoted by `q`. -/
noncomputable def vlasovMonopolePotential (q : ℝ) (x : VlasovVelocity3) : ℝ :=
  q / ‖x‖

/-- Exterior monopole field in the same normalization. -/
noncomputable def vlasovMonopoleField (q : ℝ) (x : VlasovVelocity3) : VlasovVelocity3 :=
  q • vlasovCoulombKernel x

private theorem radial_integrable_three {S : Set ℝ} (hS : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (f : ℝ → ℝ) :
    IntegrableOn (fun x : VlasovVelocity3 => f ‖x‖) {x | ‖x‖ ∈ S} ↔
      IntegrableOn (fun r => r ^ 2 * f r) S := by
  have hRegion : MeasurableSet {x : VlasovVelocity3 | ‖x‖ ∈ S} :=
    hS.preimage continuous_norm.measurable
  rw [← integrable_indicator_iff hRegion]
  have he : ({x : VlasovVelocity3 | ‖x‖ ∈ S} : Set VlasovVelocity3).indicator
      (fun x => f ‖x‖) = fun x => S.indicator f ‖x‖ := by
    funext x
    rfl
  rw [he, integrable_fun_norm_addHaar (volume : Measure VlasovVelocity3)]
  simp only [VlasovVelocity3, finrank_euclideanSpace_fin, smul_eq_mul, Nat.reduceSub]
  have he' : (fun r => r ^ 2 * S.indicator f r) =
      S.indicator (fun r => r ^ 2 * f r) := by
    funext r
    by_cases hr : r ∈ S <;> simp [hr]
  rw [he', integrableOn_indicator_iff hS.nullMeasurableSet, inter_eq_left.mpr hSpos]

private theorem radial_integral_three {S : Set ℝ} (hS : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (f : ℝ → ℝ) :
    (∫ x : VlasovVelocity3 in {x | ‖x‖ ∈ S}, f ‖x‖) =
      4 * Real.pi * ∫ r in S, r ^ 2 * f r := by
  have hRegion : MeasurableSet {x : VlasovVelocity3 | ‖x‖ ∈ S} :=
    hS.preimage continuous_norm.measurable
  rw [← integral_indicator hRegion]
  have he : ({x : VlasovVelocity3 | ‖x‖ ∈ S} : Set VlasovVelocity3).indicator
      (fun x => f ‖x‖) = fun x => S.indicator f ‖x‖ := by
    funext x
    rfl
  rw [he, integral_fun_norm_addHaar (volume : Measure VlasovVelocity3)]
  simp only [VlasovVelocity3, finrank_euclideanSpace_fin, smul_eq_mul, Nat.reduceSub, nsmul_eq_mul,
    Nat.cast_ofNat]
  have he' : (fun r => r ^ 2 * S.indicator f r) =
      S.indicator (fun r => r ^ 2 * f r) := by
    funext r
    by_cases hr : r ∈ S <;> simp [hr]
  rw [he', setIntegral_indicator hS, inter_eq_right.mpr hSpos]
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 from by positivity)]
  <;> ring

private theorem radial_inverse_cube (r : ℝ) (hr : 0 < r) :
    r ^ 2 * (r ^ 3)⁻¹ = r⁻¹ := by
  field_simp [hr.ne']

private theorem monopole_product_norm (q : ℝ) (x : VlasovVelocity3) (hx : 0 < ‖x‖) :
    ‖vlasovMonopolePotential q x • vlasovMonopoleField q x‖ =
      q ^ 2 * (‖x‖ ^ 3)⁻¹ := by
  rw [vlasovMonopolePotential, vlasovMonopoleField, norm_smul, norm_smul,
    vlasov_coulomb_kernel_norm, Real.norm_eq_abs, abs_div, abs_of_pos hx]
  change |q| / ‖x‖ * (|q| * (‖x‖ ^ 2)⁻¹) = _
  rw [show |q| / ‖x‖ * (|q| * (‖x‖ ^ 2)⁻¹) = |q| ^ 2 * (‖x‖ ^ 3)⁻¹ by
    field_simp [hx.ne']]
  rw [sq_abs]

/-- A nonzero monopole violates the potential-times-field integrability
hypothesis in at least one Cartesian component, on every exterior tail. -/
theorem vlasov_charged_tail_component_not_integrable (q R : ℝ)
    (hq : q ≠ 0) (hR : 0 < R) :
    ∃ i : Fin 3, ¬ IntegrableOn
      (fun x : VlasovVelocity3 => vlasovMonopolePotential q x * vlasovMonopoleField q x i)
      {x | R < ‖x‖} := by
  by_contra! hAll
  let μ : Measure VlasovVelocity3 := volume.restrict {x | R < ‖x‖}
  have hV : Integrable (fun x => vlasovMonopolePotential q x • vlasovMonopoleField q x) μ :=
    Integrable.of_eval_piLp (fun i => hAll i)
  have hScalar : IntegrableOn (fun x : VlasovVelocity3 => (‖x‖ ^ 3)⁻¹) {x | R < ‖x‖} := by
    refine (hV.norm.const_mul (q ^ 2)⁻¹).congr ?_
    have hM : MeasurableSet {x : VlasovVelocity3 | R < ‖x‖} :=
      (measurableSet_Ioi (a := R)).preimage continuous_norm.measurable
    filter_upwards [ae_restrict_mem (μ := volume) hM] with x hx
    rw [monopole_product_norm q x (hR.trans hx), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hq), one_mul]
  have hRadial := (radial_integrable_three measurableSet_Ioi
    (Ioi_subset_Ioi hR.le) (fun r => (r ^ 3)⁻¹)).mp hScalar
  exact not_integrableOn_Ioi_inv ((integrableOn_congr_fun
    (fun r hr => radial_inverse_cube r (hR.trans hr)) measurableSet_Ioi).mp hRadial)

/-- Although the monopole flux is not in L¹, the electric field has finite
exterior energy. The formula here is for the squared norm with no factor `1/2`. -/
theorem vlasov_monopole_exterior_field_energy (q R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x => ‖vlasovMonopoleField q x‖ ^ 2) {x | R < ‖x‖} ∧
      (∫ x in {x | R < ‖x‖}, ‖vlasovMonopoleField q x‖ ^ 2) =
        4 * Real.pi * q ^ 2 / R := by
  let f (r : ℝ) := q ^ 2 * (r ^ 4)⁻¹
  have hEq : EqOn (fun x => ‖vlasovMonopoleField q x‖ ^ 2)
      (fun x : VlasovVelocity3 => f ‖x‖) {x | R < ‖x‖} := by
    intro x hx
    have hxpos : 0 < ‖x‖ := hR.trans hx
    change ‖vlasovMonopoleField q x‖ ^ 2 = f ‖x‖
    rw [vlasovMonopoleField, norm_smul, vlasov_coulomb_kernel_norm, Real.norm_eq_abs,
      mul_pow, sq_abs]
    dsimp [f]
    field_simp [hxpos.ne']
  have hM : MeasurableSet {x : VlasovVelocity3 | R < ‖x‖} :=
    (measurableSet_Ioi (a := R)).preimage continuous_norm.measurable
  have hRad : EqOn (fun r => r ^ 2 * f r) (fun r => q ^ 2 * r ^ (-2 : ℝ)) (Ioi R) := by
    intro r hr
    have hrpos := hR.trans hr
    dsimp [f]
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.rpow_neg hrpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    field_simp [hrpos.ne']
    <;> ring
  have hPow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR
  constructor
  · exact (integrableOn_congr_fun hEq hM).mpr
      ((radial_integrable_three measurableSet_Ioi (Ioi_subset_Ioi hR.le) f).mpr
        ((integrableOn_congr_fun hRad measurableSet_Ioi).mpr (hPow.const_mul _)))
  · rw [setIntegral_congr_fun hM hEq]
    change (∫ x : VlasovVelocity3 in {x | ‖x‖ ∈ Ioi R}, f ‖x‖) = _
    rw [radial_integral_three measurableSet_Ioi (Ioi_subset_Ioi hR.le) f,
      setIntegral_congr_fun measurableSet_Ioi hRad, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
    norm_num [Real.rpow_neg_one]
    ring

/-- A cutoff transition with derivative at most `B/R` gives an annular
boundary error of order `1/R` for a cubic-decay flux. -/
theorem vlasov_coulomb_annulus_cutoff_error (F D : VlasovVelocity3 → ℝ) (A B R : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (hF : AEStronglyMeasurable F (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}))
    (hD : AEStronglyMeasurable D (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}))
    (hFlux : ∀ x, R < ‖x‖ → ‖x‖ < 2 * R → |F x| ≤ A * (‖x‖ ^ 3)⁻¹)
    (hCutoff : ∀ x, R < ‖x‖ → ‖x‖ < 2 * R → |D x| ≤ B / R) :
    IntegrableOn (fun x => D x * F x) {x | R < ‖x‖ ∧ ‖x‖ < 2 * R} ∧
      (∫ x in {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}, |D x * F x|) ≤
        4 * Real.pi * Real.log 2 * (A * B) / R := by
  let S := Ioo R (2 * R)
  let Ω : Set VlasovVelocity3 := {x | ‖x‖ ∈ S}
  let μ : Measure VlasovVelocity3 := volume.restrict Ω
  let m (x : VlasovVelocity3) := (‖x‖ ^ 3)⁻¹
  have hS : MeasurableSet S := measurableSet_Ioo
  have hSpos : S ⊆ Ioi 0 := fun _ hx => hR.trans hx.1
  have hΩ : MeasurableSet Ω := hS.preimage continuous_norm.measurable
  have hInv : IntegrableOn (fun r : ℝ => r⁻¹) S :=
    ((continuousOn_id.inv₀ (fun r (hr : r ∈ Icc R (2 * R)) =>
      (hR.trans_le hr.1).ne')).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hRed : EqOn (fun r : ℝ => r ^ 2 * (r ^ 3)⁻¹) (fun r => r⁻¹) S :=
    fun r hr => radial_inverse_cube r (hSpos hr)
  have hI : Integrable m μ :=
    (radial_integrable_three hS hSpos (fun r => (r ^ 3)⁻¹)).mpr
      ((integrableOn_congr_fun hRed hS).mpr hInv)
  have hM : (∫ x in Ω, m x) = 4 * Real.pi * Real.log 2 := by
    rw [radial_integral_three hS hSpos (fun r => (r ^ 3)⁻¹), setIntegral_congr_fun hS hRed]
    have hRR : R ≤ 2 * R := by linarith
    rw [show S = Ioo R (2 * R) from rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hRR, integral_inv (notMem_uIcc_of_lt hR (by positivity))]
    congr 2
    field_simp
  have hBound : ∀ᵐ x ∂μ, ‖D x * F x‖ ≤ (A * B / R) * m x := by
    filter_upwards [ae_restrict_mem (μ := volume) hΩ] with x hx
    have hx' : R < ‖x‖ ∧ ‖x‖ < 2 * R := hx
    have h := mul_le_mul (hCutoff x hx'.1 hx'.2) (hFlux x hx'.1 hx'.2)
      (abs_nonneg _) (div_nonneg hB hR.le)
    rw [Real.norm_eq_abs, abs_mul]
    exact h.trans_eq (by ring)
  have hDF : Integrable (fun x => D x * F x) μ :=
    (hI.const_mul (A * B / R)).mono' (hD.mul hF) hBound
  refine ⟨hDF, ?_⟩
  change (∫ x, |D x * F x| ∂μ) ≤ _
  have hMbound : Integrable (fun x => (A * B / R) * m x) μ := hI.const_mul _
  have hAbsBound : (fun x => |D x * F x|) ≤ᵐ[μ] fun x => (A * B / R) * m x := by
    change ∀ᵐ x ∂μ, |D x * F x| ≤ (A * B / R) * m x
    simpa only [Real.norm_eq_abs] using hBound
  have hLe := integral_mono_ae hDF.abs hMbound hAbsBound
  refine hLe.trans_eq ?_
  rw [integral_const_mul, show (∫ x, m x ∂μ) = (∫ x in Ω, m x) from rfl, hM]
  ring

end Coelestis.Plasma
