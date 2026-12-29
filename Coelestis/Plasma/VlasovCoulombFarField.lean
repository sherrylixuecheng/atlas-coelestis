import Coelestis.Plasma.VlasovChargedCoulombTail
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PL-05 · Exterior Coulomb integrals and the cutoff error for compact charge

The signed charge density is Lebesgue integrable in three dimensions and
vanishes almost everywhere outside the ball of radius `S ≥ 0`. At a point
with radius `r > S`, the actual Coulomb potential and field integrals
converge absolutely. With `M = ∫ |ρ|`, they are bounded in norm by
`M/(r−S)` and `M/(r−S)²`, respectively. The kernel convention omits the
factor `1/(4π)`.

For `R ≥ 2S`, the potential-times-field flux is bounded by `8M²/r³`
on the annulus beginning at radius `R`. Joint a.e. measurability yields
a.e. measurability of the flux. The PL-93 cutoff estimate then controls
the error for a cutoff derivative bounded by `B/R`.

The statements concern a fixed signed charge density. They do not prove
a multipole expansion, identify the field as the derivative of the
potential, or establish time-dependent Vlasov–Poisson energy conservation.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- Coulomb potential of a signed spatial charge distribution. -/
noncomputable def vlasovCoulombPotentialOfDensity (ρ : VlasovVelocity3 → ℝ)
    (x : VlasovVelocity3) : ℝ := ∫ y, ρ y * ‖x - y‖⁻¹

/-- Coulomb field of a signed spatial charge distribution. -/
noncomputable def vlasovCoulombFieldOfDensity (ρ : VlasovVelocity3 → ℝ)
    (x : VlasovVelocity3) : VlasovVelocity3 := ∫ y, ρ y • vlasovCoulombKernel (x - y)

private theorem compact_charge_weighted_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : VlasovVelocity3 → ℝ) (K : VlasovVelocity3 → E) (S C : ℝ)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hK : AEStronglyMeasurable K volume) (hBound : ∀ y, ‖y‖ ≤ S → ‖K y‖ ≤ C) :
    Integrable (fun y => ρ y • K y) ∧ ‖∫ y, ρ y • K y‖ ≤ C * ∫ y, |ρ y| := by
  have hInt := hρ.abs.const_mul C
  have hDom : ∀ᵐ y ∂volume, ‖ρ y • K y‖ ≤ C * |ρ y| := by
    filter_upwards [hSupp] with y hy
    by_cases hyS : ‖y‖ ≤ S
    · rw [norm_smul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hBound y hyS) (abs_nonneg _)
    · simp [hy (lt_of_not_ge hyS)]
  refine ⟨hInt.mono' (hρ.aestronglyMeasurable.smul hK) hDom, ?_⟩
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le hInt hDom

private theorem coulomb_kernel_measurable : Measurable vlasovCoulombKernel := by
  unfold vlasovCoulombKernel
  fun_prop

private theorem coulomb_integrals_aestronglyMeasurable (ρ : VlasovVelocity3 → ℝ)
    (hρ : Integrable ρ) :
    AEStronglyMeasurable (vlasovCoulombPotentialOfDensity ρ) volume ∧
      AEStronglyMeasurable (vlasovCoulombFieldOfDensity ρ) volume := by
  let μ : Measure VlasovVelocity3 := volume
  have hPair : AEStronglyMeasurable (fun p : VlasovVelocity3 × VlasovVelocity3 => ρ p.2)
      (μ.prod μ) := hρ.aestronglyMeasurable.comp_snd
  have hSub : Measurable (fun p : VlasovVelocity3 × VlasovVelocity3 => p.1 - p.2) := by
    fun_prop
  have hPotential : Measurable (fun p : VlasovVelocity3 × VlasovVelocity3 => ‖p.1 - p.2‖⁻¹) := by
    fun_prop
  exact ⟨(hPair.mul hPotential.aestronglyMeasurable).integral_prod_right',
    (hPair.smul (coulomb_kernel_measurable.comp hSub).aestronglyMeasurable).integral_prod_right'⟩

/-- Outside a ball containing the charge, the distance to its support
controls both actual Coulomb integrals without a density height bound. -/
theorem vlasov_compact_charge_exterior_coulomb (ρ : VlasovVelocity3 → ℝ) (S : ℝ)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (x : VlasovVelocity3) (hx : S < ‖x‖) :
    Integrable (fun y => ρ y * ‖x - y‖⁻¹) ∧
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
    |vlasovCoulombPotentialOfDensity ρ x| ≤ (∫ y, |ρ y|) / (‖x‖ - S) ∧
    ‖vlasovCoulombFieldOfDensity ρ x‖ ≤ (∫ y, |ρ y|) / (‖x‖ - S) ^ 2 := by
  have hSep : 0 < ‖x‖ - S := sub_pos.mpr hx
  have hDist (y : VlasovVelocity3) (hy : ‖y‖ ≤ S) : ‖x‖ - S ≤ ‖x - y‖ := by
    have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - y) y
    linarith
  have hKp : Measurable (fun y : VlasovVelocity3 => ‖x - y‖⁻¹) := by fun_prop
  have hKs : Measurable (fun y : VlasovVelocity3 => x - y) := by fun_prop
  have hp := compact_charge_weighted_integral ρ (fun y => ‖x - y‖⁻¹) S (‖x‖ - S)⁻¹
    hρ hSupp hKp.aestronglyMeasurable (fun y hy => ?_)
  · have he := compact_charge_weighted_integral ρ (fun y => vlasovCoulombKernel (x - y)) S
      ((‖x‖ - S) ^ 2)⁻¹ hρ hSupp
      (coulomb_kernel_measurable.comp hKs).aestronglyMeasurable (fun y hy => by
        rw [vlasov_coulomb_kernel_norm]
        exact inv_anti₀ (pow_pos hSep 2) (pow_le_pow_left₀ hSep.le (hDist y hy) 2))
    refine ⟨hp.1, he.1, ?_, ?_⟩
    · simpa [vlasovCoulombPotentialOfDensity, Real.norm_eq_abs, smul_eq_mul, div_eq_mul_inv,
        mul_comm] using hp.2
    · simpa only [vlasovCoulombFieldOfDensity, div_eq_mul_inv, mul_comm] using he.2
  · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_anti₀ hSep (hDist y hy)

/-- For the actual Coulomb integrals of the charge, each component of
the potential-times-field cutoff error has an explicit inverse-radius bound. -/
theorem vlasov_compact_charge_coulomb_cutoff_error (ρ D : VlasovVelocity3 → ℝ)
    (S B R : ℝ) (i : Fin 3) (hB : 0 ≤ B) (hR : 0 < R) (hRS : 2 * S ≤ R)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hD : AEStronglyMeasurable D (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}))
    (hCutoff : ∀ x, R < ‖x‖ → ‖x‖ < 2 * R → |D x| ≤ B / R) :
    IntegrableOn
      (fun x => D x * (vlasovCoulombPotentialOfDensity ρ x * vlasovCoulombFieldOfDensity ρ x i))
      {x | R < ‖x‖ ∧ ‖x‖ < 2 * R} ∧
    (∫ x in {x | R < ‖x‖ ∧ ‖x‖ < 2 * R},
      |D x * (vlasovCoulombPotentialOfDensity ρ x * vlasovCoulombFieldOfDensity ρ x i)|) ≤
        32 * Real.pi * Real.log 2 * (∫ y, |ρ y|) ^ 2 * B / R := by
  let M : ℝ := ∫ y, |ρ y|
  let F (x : VlasovVelocity3) := vlasovCoulombPotentialOfDensity ρ x *
    vlasovCoulombFieldOfDensity ρ x i
  have hM : 0 ≤ M := integral_nonneg (fun y => abs_nonneg _)
  have hMeas := coulomb_integrals_aestronglyMeasurable ρ hρ
  have hF : AEStronglyMeasurable F (volume.restrict {x | R < ‖x‖ ∧ ‖x‖ < 2 * R}) :=
    (hMeas.1.mul (hMeas.2.eval_piLp i)).mono_measure Measure.restrict_le_self
  have hBound (x : VlasovVelocity3) (hx : R < ‖x‖) (_ : ‖x‖ < 2 * R) :
      |F x| ≤ 8 * M ^ 2 * (‖x‖ ^ 3)⁻¹ := by
    have hr : 0 < ‖x‖ := hR.trans hx
    have hHalf : 0 < ‖x‖ / 2 := half_pos hr
    have hSep : ‖x‖ / 2 ≤ ‖x‖ - S := by linarith
    have hOut : S < ‖x‖ := by linarith
    obtain ⟨_, _, hp, he⟩ := vlasov_compact_charge_exterior_coulomb ρ S hρ hSupp x hOut
    have hPotential : |vlasovCoulombPotentialOfDensity ρ x| ≤ M / (‖x‖ / 2) :=
      hp.trans (div_le_div_of_nonneg_left hM hHalf hSep)
    have hField : |vlasovCoulombFieldOfDensity ρ x i| ≤ M / (‖x‖ / 2) ^ 2 := by
      have hCoord : |vlasovCoulombFieldOfDensity ρ x i| ≤ ‖vlasovCoulombFieldOfDensity ρ x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vlasovCoulombFieldOfDensity ρ x) i
      exact hCoord.trans (he.trans (div_le_div_of_nonneg_left hM (pow_pos hHalf 2)
        (pow_le_pow_left₀ hHalf.le hSep 2)))
    change |vlasovCoulombPotentialOfDensity ρ x * vlasovCoulombFieldOfDensity ρ x i| ≤ _
    rw [abs_mul]
    refine (mul_le_mul hPotential hField (abs_nonneg _) (div_nonneg hM hHalf.le)).trans_eq ?_
    field_simp [hr.ne']
    ring
  obtain ⟨hInt, hEst⟩ := vlasov_coulomb_annulus_cutoff_error F D (8 * M ^ 2) B R
    hR hB hF hD hBound hCutoff
  refine ⟨hInt, hEst.trans_eq ?_⟩
  dsimp only [M]
  ring

end Coelestis.Plasma
