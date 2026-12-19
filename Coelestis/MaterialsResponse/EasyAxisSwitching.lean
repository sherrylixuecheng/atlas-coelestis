import Stoodfast.Materials.Magnetism

/-!
# MR-25 · Easy-axis switching in the Stoner–Wohlfarth energy

For positive anisotropy K, permeability μ₀ and saturation magnetization Mₛ,
a field applied along the easy axis favors the angle zero over its antiparallel
orientation π. Factoring the energy difference in the displacement u from π
shows that π is a strict local minimum below the anisotropy field and a strict
local maximum at and above it. This derives the stability threshold for
the easy-axis branch without assuming a nonzero second derivative at equality.
-/

namespace Coelestis.MaterialsResponse

open Filter Topology Stoodfast.Materials.Magnetism

private theorem antiparallel_energy_difference (K B u : ℝ) :
    energy K 1 1 B 0 (Real.pi + u) - energy K 1 1 B 0 Real.pi =
      (1 - Real.cos u) * (K * (1 + Real.cos u) - B) := by
  have hTrig : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq u]
  simp [energy, Real.sin_add, Real.cos_add, hTrig]
  ring

/-- The antiparallel easy-axis branch is stable below the anisotropy field. -/
theorem easy_axis_antiparallel_stable {K μ₀ Mₛ H : ℝ} (hμ : 0 < μ₀) (hM : 0 < Mₛ)
    (hField : H < 2 * K / (μ₀ * Mₛ)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), energy K μ₀ Mₛ H 0 Real.pi <
      energy K μ₀ Mₛ H 0 (Real.pi + u) := by
  have hB : μ₀ * Mₛ * H < 2 * K := by
    have hh := (lt_div_iff₀ (mul_pos hμ hM)).1 hField
    linarith [mul_comm H (μ₀ * Mₛ)]
  have hcont : Continuous (fun u => K * (1 + Real.cos u) - μ₀ * Mₛ * H) := by fun_prop
  have hAtZero : 0 < K * (1 + Real.cos 0) - μ₀ * Mₛ * H := by
    rw [Real.cos_zero]
    linarith
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < K * (1 + Real.cos u) - μ₀ * Mₛ * H :=
    hcont.continuousAt.eventually (eventually_gt_nhds hAtZero)
  have hAbs : ContinuousAt (fun u : ℝ => |u|) 0 := continuous_abs.continuousAt
  have habs : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < Real.pi :=
    hAbs.eventually (eventually_lt_nhds (show |(0 : ℝ)| < Real.pi by simp [Real.pi_pos]))
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, habs.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu hnear' (hne : u ≠ 0)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := |u|) (by simp)
    hnear'.le (abs_pos.mpr hne)
  rw [Real.cos_zero, Real.cos_abs] at hcos
  have hdiff := antiparallel_energy_difference K (μ₀ * Mₛ * H) u
  simp only [energy, one_mul] at hdiff
  apply sub_pos.mp
  rw [show energy K μ₀ Mₛ H 0 (Real.pi + u) - energy K μ₀ Mₛ H 0 Real.pi =
      (1 - Real.cos u) * (K * (1 + Real.cos u) - μ₀ * Mₛ * H) by simpa [energy] using hdiff]
  exact mul_pos (sub_pos.mpr hcos) hu

/-- At and above the anisotropy field the antiparallel branch is a strict local maximum. -/
theorem easy_axis_antiparallel_unstable {K μ₀ Mₛ H : ℝ} (hK : 0 < K)
    (hμ : 0 < μ₀) (hM : 0 < Mₛ) (hField : 2 * K / (μ₀ * Mₛ) ≤ H) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), energy K μ₀ Mₛ H 0 (Real.pi + u) <
      energy K μ₀ Mₛ H 0 Real.pi := by
  have hB : 2 * K ≤ μ₀ * Mₛ * H := by
    have hh := (div_le_iff₀ (mul_pos hμ hM)).1 hField
    linarith [mul_comm H (μ₀ * Mₛ)]
  have hAbs : ContinuousAt (fun u : ℝ => |u|) 0 := continuous_abs.continuousAt
  have habs : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < Real.pi :=
    hAbs.eventually (eventually_lt_nhds (show |(0 : ℝ)| < Real.pi by simp [Real.pi_pos]))
  filter_upwards [habs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with u hnear (hne : u ≠ 0)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := |u|) (by simp)
    hnear.le (abs_pos.mpr hne)
  rw [Real.cos_zero, Real.cos_abs] at hcos
  have ht : K * (1 + Real.cos u) < μ₀ * Mₛ * H :=
    lt_of_lt_of_le (by nlinarith [mul_pos hK (sub_pos.mpr hcos)]) hB
  have hdiff : energy K μ₀ Mₛ H 0 (Real.pi + u) - energy K μ₀ Mₛ H 0 Real.pi =
      (1 - Real.cos u) * (K * (1 + Real.cos u) - μ₀ * Mₛ * H) := by
    simpa [energy] using antiparallel_energy_difference K (μ₀ * Mₛ * H) u
  apply sub_neg.mp
  rw [hdiff]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hcos) (sub_neg.mpr ht)

end Coelestis.MaterialsResponse
