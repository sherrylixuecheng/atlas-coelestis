import Coelestis.CriticalPhenomena.BerlinKacCriticalBeta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# When the condensed torus limit of the spherical model holds (CP-57)

Theory: at low temperature the per-site saddle action of the periodic hypercube tends to
`-∫ log g` (CP-57), under the hypothesis `∫ g⁻¹ ≤ β`.
Setting: `d ≥ 3`, `β > 0`, and any sequence of positive finite-volume saddles.
Proved: for `β` below the critical value the limit exists and is strictly smaller than
`-∫ log g`; hence the condensed limit formula holds exactly when `β` is at least critical.
Proof sketch: the quantitative cell estimate CP-58 gives the limit `F(m*)`; the variational
identity and strict inequality of CP-59 compare it with `-∫ log g`.
Not covered: `d ≤ 2`, where `g⁻¹` is not integrable and CP-57 fails for another reason.
Catalogue id: CP-57. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open MeasureTheory Filter
open scoped Topology

/-- Uncondensed torus limit of the saddle action along any sequence of finite saddles. -/
theorem berlinKac_torus_uncondensed_limit (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) (m : ℕ → ℝ) (hm : ∀ L, 0 < m L)
    (hSaddle : ∀ L, berlinKacResolvent (berlinKacTorusGap d L) (m L) =
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β) :
    Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β)) := by
  obtain ⟨ms, hms, hRoot⟩ := (berlinKac_cube_mass_exists_iff_highDim d hd hβ).mpr hβc
  rw [berlinKac_variationalFreeEnergy_eq_root d hd hms hRoot]
  let ε : ℕ → ℝ := fun L => (d : ℝ) * (2 * Real.pi / (L + 1 : ℝ))
  have hNear (L : ℕ) : |berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms| ≤
      β * ε L + ε L / ms := by
    have hNonempty : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
    exact berlinKac_cells_saddle_action_near (μ := volume.restrict (bkCube d)) bkCubeGap
      (berlinKacTorusGap d L) (bkCell L) β ms (m L) (ε L) (bk_uniform_cells d L)
      (Eventually.of_forall bkCubeGap_nonneg) hms (hm L) (by positivity)
      (berlinKacTorusGap_nonneg d L) (bk_cube_integrable_log d hms)
      (bk_cube_integrable_inv d hms) hRoot (hSaddle L) (bk_cube_mesh_error d L)
  have hEps : Tendsto ε atTop (𝓝 0) := by
    have hCast : Tendsto (fun L : ℕ => (L : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hDiv := (hCast.const_div_atTop (2 * Real.pi)).const_mul (d : ℝ)
    simpa only [mul_zero] using hDiv
  have hBound : Tendsto (fun L => β * ε L + ε L / ms) atTop (𝓝 0) := by
    have h := (hEps.const_mul β).add (hEps.div_const ms)
    simpa only [mul_zero, zero_div, add_zero] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun L => by rw [Real.norm_eq_abs]; exact hNear L) hBound

/-- The conclusion of CP-57 holds exactly at and above the critical inverse temperature. -/
theorem berlinKac_condensed_limit_iff (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) :
    (∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap d L) (m L) =
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β) ∧
      Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (-(∫ x in bkCube d, Real.log (bkCubeGap x))))) ↔
      ∫ x in bkCube d, (bkCubeGap x)⁻¹ ≤ β := by
  rw [berlinKac_cube_integral_inv_gap d hd]
  constructor
  · rintro ⟨m, hm, hLimit⟩
    by_contra hBelow
    have hβc : β < (berlinKacCriticalBeta d).toReal := not_le.mp hBelow
    have hOther := berlinKac_torus_uncondensed_limit d hd hβ hβc m (fun L => (hm L).1)
      (fun L => (hm L).2)
    have hSame := tendsto_nhds_unique hOther hLimit
    exact (berlinKac_variationalFreeEnergy_lt d hd hβ hβc).ne hSame
  · intro hAbove
    exact berlinKac_torus_condensed_limit d β hβ (berlinKac_cube_gap_pos_ae d hd)
      (berlinKac_cube_integrable_log_gap d hd) (berlinKac_cube_integrable_inv_gap d hd)
      ((berlinKac_cube_integral_inv_gap d hd).trans_le hAbove)

/-- CP-57 without `∫ g⁻¹ ≤ β` is false in three dimensions; all its other hypotheses hold. -/
theorem berlinKac_condensed_limit_counterexample :
    ∃ β : ℝ, 0 < β ∧
      (∀ᵐ x ∂volume.restrict (bkCube 3), 0 < bkCubeGap x) ∧
      IntegrableOn (fun x : Fin 3 → ℝ => Real.log (bkCubeGap x)) (bkCube 3) ∧
      IntegrableOn (fun x : Fin 3 → ℝ => (bkCubeGap x)⁻¹) (bkCube 3) ∧
      ¬ ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap 3 L) (m L) =
          (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) * β) ∧
        Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap 3 L) β (m L) /
          (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
          (𝓝 (-(∫ x in bkCube 3, Real.log (bkCubeGap x)))) := by
  have hCritical := berlinKacCriticalBeta_toReal_pos 3 le_rfl
  have hHalf : 0 < (berlinKacCriticalBeta 3).toReal / 2 := half_pos hCritical
  refine ⟨(berlinKacCriticalBeta 3).toReal / 2, hHalf, berlinKac_cube_gap_pos_ae 3 le_rfl,
    berlinKac_cube_integrable_log_gap 3 le_rfl, berlinKac_cube_integrable_inv_gap 3 le_rfl, ?_⟩
  rw [berlinKac_condensed_limit_iff 3 le_rfl hHalf, berlinKac_cube_integral_inv_gap 3 le_rfl]
  linarith

end Coelestis.CriticalPhenomena
