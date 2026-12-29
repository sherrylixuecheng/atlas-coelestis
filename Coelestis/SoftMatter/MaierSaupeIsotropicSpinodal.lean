import Coelestis.SoftMatter.MaierSaupeContinuumCoexistence

/-!
# PS-14 · Isotropic spinodal in the signed uniaxial Maier–Saupe free energy

Use the molecular field x and the inverse coupling b. The angular partition
integral gives a quadratic energy coefficient b − 1/10 at the isotropic state.
At b = 1/10 the cubic coefficient is −1/105, so small positive and negative
fields have opposite energy signs. Combining the local calculation with the
continuum coexistence theorem shows that the isotropic state remains a strict
local minimum in an interval where a positive field has lower energy.

These are signed uniaxial field variations. The theorem does not classify
biaxial states or assert a kinetic lifetime for the isotropic state.
Source model: Maier and Saupe (1958), DOI 10.1515/zna-1958-0716.
Catalogue id: PS-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Filter Set
open scoped Topology

/-- The signed uniaxial free energy in molecular-field coordinates. -/
noncomputable def maierSaupeIsotropicEnergy (b x : ℝ) : ℝ :=
  b * x ^ 2 - Real.log (maierSaupeAngularZ x)

/-- The quadratic energy coefficient at the isotropic state. -/
theorem maierSaupe_isotropic_quadratic_limit (b : ℝ) :
    Tendsto (fun x : ℝ => maierSaupeIsotropicEnergy b x / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (b - 1 / 10)) := by
  have hR : Tendsto maierSaupeLogQuotient (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 10)) := by
    have hAtZero : maierSaupeLogQuotient 0 = 1 / 10 := by
      simp [maierSaupeLogQuotient]
    rw [← hAtZero]
    exact maierSaupe_logQuotient_derivative.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEq : (fun x : ℝ => b - maierSaupeLogQuotient x) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => maierSaupeIsotropicEnergy b x / x ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [maierSaupeLogQuotient, if_neg hx, maierSaupeIsotropicEnergy, sub_div,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  exact ((tendsto_const_nhds (x := b)).sub hR).congr' hEq

/-- At the spinodal the leading energy term is cubic and has coefficient −1/105. -/
theorem maierSaupe_isotropic_spinodal_cubic_limit :
    Tendsto (fun x : ℝ => maierSaupeIsotropicEnergy (1 / 10) x / x ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 105)) := by
  have hSlope := maierSaupe_logQuotient_derivative.tendsto_slope_zero
  have hR0 : maierSaupeLogQuotient 0 = 1 / 10 := by simp [maierSaupeLogQuotient]
  have hEq :
      (fun x : ℝ => -(x⁻¹ • (maierSaupeLogQuotient (0 + x) - maierSaupeLogQuotient 0))) =ᶠ[
        𝓝[≠] (0 : ℝ)] (fun x : ℝ => maierSaupeIsotropicEnergy (1 / 10) x / x ^ 3) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [hR0, zero_add, smul_eq_mul, maierSaupeLogQuotient, if_neg hx, maierSaupeIsotropicEnergy]
    field_simp [hx] <;> ring
  simpa only [neg_div] using hSlope.neg.congr' hEq

/-- Local energy signs below, above and at the isotropic stability threshold. -/
theorem maierSaupe_isotropic_local_signs :
    (∀ b : ℝ, 1 / 10 < b →
      ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), 0 < maierSaupeIsotropicEnergy b x) ∧
    (∀ b : ℝ, b < 1 / 10 →
      ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), maierSaupeIsotropicEnergy b x < 0) ∧
    (∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), maierSaupeIsotropicEnergy (1 / 10) x < 0) ∧
    (∀ᶠ x : ℝ in 𝓝[<] (0 : ℝ), 0 < maierSaupeIsotropicEnergy (1 / 10) x) := by
  have hCubic :=
    maierSaupe_isotropic_spinodal_cubic_limit.eventually
      (Iio_mem_nhds (by norm_num : (-1 / 105 : ℝ) < 0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have h := (maierSaupe_isotropic_quadratic_limit b).eventually
      (Ioi_mem_nhds (sub_pos.mpr hb))
    filter_upwards [h, self_mem_nhdsWithin] with x hx (hn : x ≠ 0)
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hn)).mp hx
  · intro b hb
    have h := (maierSaupe_isotropic_quadratic_limit b).eventually
      (Iio_mem_nhds (sub_neg.mpr hb))
    filter_upwards [h, self_mem_nhdsWithin] with x hx (hn : x ≠ 0)
    exact (div_neg_iff.mp hx).elim
      (fun h => False.elim ((not_lt_of_ge (sq_nonneg x)) h.2)) (fun h => h.1)
  · filter_upwards [hCubic.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin]
      with x hx (hp : 0 < x)
    exact (div_neg_iff.mp hx).elim
      (fun h => False.elim ((not_lt_of_ge (pow_pos hp 3).le) h.2)) (fun h => h.1)
  · filter_upwards [hCubic.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin]
      with x hx (hn : x < 0)
    have hPow : x ^ 3 < 0 := by
      nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn.ne) hn]
    exact (div_neg_iff.mp hx).elim (fun h => h.1)
      (fun h => False.elim ((not_lt_of_ge hPow.le) h.2))

/-- Between the spinodal and coexistence, a strict local isotropic minimum has a lower-energy competitor. -/
theorem maierSaupe_isotropic_metastability :
    ∃ bc y : ℝ, 1 / 10 < bc ∧ 0 < y ∧
      ∀ b : ℝ, 1 / 10 < b → b < bc →
        (∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
          maierSaupeIsotropicEnergy b 0 < maierSaupeIsotropicEnergy b x) ∧
        maierSaupeIsotropicEnergy b y < maierSaupeIsotropicEnergy b 0 := by
  obtain ⟨bc, y, hb, hy, _, _, _, _, hBelow⟩ :=
    maierSaupe_continuum_prolate_coexistence
  refine ⟨bc, y, hb, hy, ?_⟩
  intro b hbLocal hbGlobal
  have hZero : maierSaupeIsotropicEnergy b 0 = 0 := by
    norm_num [maierSaupeIsotropicEnergy, maierSaupeAngularZ,
      intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hZero]
    exact maierSaupe_isotropic_local_signs.1 b hbLocal
  · exact hBelow b hbGlobal 0 ⟨le_rfl, hy⟩

end Coelestis.SoftMatter
