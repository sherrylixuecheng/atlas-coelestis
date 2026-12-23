import Coelestis.CriticalPhenomena.BerlinKacCriticalBeta

/-!
# Tests for CP-19 · Berlin–Kac critical inverse temperature

* Known answers: in dimension `0` the symbol vanishes and the cube has volume one, so the
  resolvent is `u⁻¹` and `β_c(0) = ∞`; `β_c(1) = β_c(2) = ∞` (infrared divergence);
  `β_c(3)` is a finite positive real.
* Non-vacuity: in three dimensions `β = β_c/2` satisfies the hypotheses of
  `berlinKac_torus_freeEnergy_limit_highDim`; in two dimensions `β = 10` (any temperature)
  satisfies those of `berlinKac_torus_freeEnergy_limit_lowDim`; the phase-transition
  criterion holds in `d = 3` and fails in `d = 2`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open MeasureTheory Filter Real
open scoped ENNReal

/-- Known answer: in dimension zero the resolvent is `(u)⁻¹` (flat symbol, unit volume). -/
example (u : ℝ) : berlinKacCubeResolvent 0 u = (ENNReal.ofReal u)⁻¹ := by
  have hvol : volume (bkCube 0) = 1 := by simp [bkCube, Real.volume_pi_Ico]
  simp [berlinKacCubeResolvent, bkCubeGap, hvol]

/-- Known answer: the one-dimensional critical inverse temperature is infinite. -/
example : berlinKacCriticalBeta 1 = ∞ := (berlinKacCriticalBeta_eq_top_iff 1).mpr (by norm_num)

/-- Known answer: the two-dimensional critical inverse temperature is infinite. -/
example : berlinKacCriticalBeta 2 = ∞ := (berlinKacCriticalBeta_eq_top_iff 2).mpr le_rfl

/-- Known answer: the three-dimensional critical inverse temperature is finite and positive. -/
example : berlinKacCriticalBeta 3 < ∞ ∧ 0 < (berlinKacCriticalBeta 3).toReal :=
  ⟨(berlinKacCriticalBeta_lt_top_iff 3).mpr (by norm_num),
    berlinKacCriticalBeta_toReal_pos 3 le_rfl⟩

/-- Non-vacuity (`d = 3`): `β = β_c/2` lies in the uncondensed phase, so the free-energy limit
applies there. -/
example : ∃ ms : ℝ, 0 < ms ∧
    ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = (berlinKacCriticalBeta 3).toReal / 2 := by
  have hpos := berlinKacCriticalBeta_toReal_pos 3 le_rfl
  obtain ⟨ms, hms, hI, -⟩ := berlinKac_torus_freeEnergy_limit_highDim 3 le_rfl _
    (half_pos hpos) (half_lt_self hpos)
  exact ⟨ms, hms, hI⟩

/-- Non-vacuity (`d = 3`): at `β = β_c` there is no positive root (no uncondensed solution). -/
example : ¬ ∃ ms : ℝ, 0 < ms ∧
    ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = (berlinKacCriticalBeta 3).toReal :=
  berlinKac_no_mass_of_criticalBeta_le 3 (berlinKacCriticalBeta_toReal_pos 3 le_rfl)
    (ENNReal.ofReal_toReal ((berlinKacCriticalBeta_lt_top_iff 3).mpr (by norm_num)).ne).ge

/-- Non-vacuity (`d = 2`): at the low temperature `β = 10` the spherical equation still has a
positive root. -/
example : ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 2, (ms + bkCubeGap x)⁻¹ = 10 := by
  obtain ⟨ms, hms, hI, -⟩ := berlinKac_torus_freeEnergy_limit_lowDim 2 (by norm_num) le_rfl 10
    (by norm_num)
  exact ⟨ms, hms, hI⟩

/-- The criterion holds in three dimensions. -/
example : ∃ βc : ℝ, 0 < βc ∧ ∀ β : ℝ, 0 < β →
    ((∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 3, (ms + bkCubeGap x)⁻¹ = β) ↔ β < βc) :=
  (berlinKac_phaseTransition_iff 3).mpr (by norm_num)

/-- The criterion fails in two dimensions. -/
example : ¬ ∃ βc : ℝ, 0 < βc ∧ ∀ β : ℝ, 0 < β →
    ((∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube 2, (ms + bkCubeGap x)⁻¹ = β) ↔ β < βc) := by
  rw [berlinKac_phaseTransition_iff]
  norm_num

/-!
## CP-59.18–CP-59.28 · non-analytic limiting free energy

* Known answer: in dimension `0` the symbol vanishes and the cube has unit volume, so
  `F_β(u) = β u - log u`; at `β = e⁻²` the infimum over `u ≥ 0` is attained at the interior
  point `u = e²` and equals `ψ_0(e⁻²) = 1 + log β = -1`.
* Non-vacuity: in three dimensions `β = β_c/2` satisfies the hypotheses of (ii) and `β = β_c`,
  `2 β_c` those of (i), giving a strict drop `ψ_3(β_c/2) < ψ_3(β_c) = ψ_3(2 β_c)`; the
  non-analyticity theorem applies with `a = 1`, `b = 0`; the thermodynamic corollaries apply at
  `β = β_c/2` and `β = β_c`.
-/

section NonAnalyticity

open scoped Topology

private lemma action_dim0 (β u : ℝ) :
    berlinKacLimitAction (volume.restrict (bkCube 0)) bkCubeGap β u = β * u - Real.log u := by
  have hvol : volume (bkCube 0) = 1 := by simp [bkCube, Real.volume_pi_Ico]
  simp [berlinKacLimitAction, bkCubeGap, hvol, Measure.real]

/-- Known answer: `ψ_0(e⁻²) = -1`, attained at `u = e²`. -/
example : berlinKacVariationalFreeEnergy 0 (Real.exp (-2)) = -1 := by
  have hlow : ∀ u : Set.Ici (0 : ℝ),
      -1 ≤ berlinKacLimitAction (volume.restrict (bkCube 0)) bkCubeGap (Real.exp (-2)) u := by
    rintro ⟨u, hu⟩
    rw [action_dim0]
    rcases (Set.mem_Ici.mp hu).eq_or_lt with h | h
    · subst h; simp
    · have hl := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-2)) h)
      rw [Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp] at hl
      show -1 ≤ Real.exp (-2) * u - Real.log u
      linarith
  have hat : berlinKacLimitAction (volume.restrict (bkCube 0)) bkCubeGap (Real.exp (-2))
      (Real.exp 2) = -1 := by
    rw [action_dim0, ← Real.exp_add, Real.log_exp]; norm_num
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
  unfold berlinKacVariationalFreeEnergy
  apply le_antisymm
  · rw [← hat]
    have hbdd : BddBelow (Set.range fun u : Set.Ici (0 : ℝ) =>
        berlinKacLimitAction (volume.restrict (bkCube 0)) bkCubeGap (Real.exp (-2)) u) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hlow u
    exact ciInf_le hbdd ⟨Real.exp 2, (Real.exp_pos 2).le⟩
  · exact le_ciInf hlow

/-- Non-vacuity of (i) and (ii) together: a strict drop of `ψ_3` below `β_c`. -/
example : berlinKacVariationalFreeEnergy 3 ((berlinKacCriticalBeta 3).toReal / 2) <
    berlinKacVariationalFreeEnergy 3 (berlinKacCriticalBeta 3).toReal ∧
    berlinKacVariationalFreeEnergy 3 (berlinKacCriticalBeta 3).toReal =
      berlinKacVariationalFreeEnergy 3 (2 * (berlinKacCriticalBeta 3).toReal) := by
  have hβc := berlinKacCriticalBeta_toReal_pos 3 le_rfl
  have h1 := berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le 3 le_rfl
    (β := (berlinKacCriticalBeta 3).toReal) le_rfl
  have h2 := berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le 3 le_rfl
    (β := 2 * (berlinKacCriticalBeta 3).toReal) (by linarith)
  have h3 := berlinKac_variationalFreeEnergy_lt 3 le_rfl
    (β := (berlinKacCriticalBeta 3).toReal / 2) (by linarith) (by linarith)
  rw [h1, h2]
  exact ⟨h3, rfl⟩

/-- Non-vacuity of (iii) with `a = 1`, `b = 0`: `ψ_3` has no analytic germ at `β_c`. -/
example : ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta 3).toReal ∧
    f =ᶠ[𝓝 (berlinKacCriticalBeta 3).toReal] berlinKacVariationalFreeEnergy 3 := by
  have h := berlinKac_variationalFreeEnergy_not_analyticAt 3 le_rfl (fun _ => 1) (fun _ => 0)
    analyticAt_const analyticAt_const one_ne_zero
  simpa using h

/-- Non-vacuity of the uncondensed thermodynamic corollary at `β = β_c/2`. -/
example : Tendsto (fun L : ℕ =>
    (Real.log (berlinKacHardPartition (fun k : Fin 3 → Fin (L + 1) =>
        -((berlinKacCriticalBeta 3).toReal / 2 * berlinKacTorusGap 3 L k))) +
      (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) / 2 *
        Real.log (Fintype.card (Fin 3 → Fin (L + 1)))) /
      (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
    (𝓝 (berlinKacVariationalFreeEnergy 3 ((berlinKacCriticalBeta 3).toReal / 2) / 2 +
      Real.log (2 * π / ((berlinKacCriticalBeta 3).toReal / 2)) / 2)) := by
  have hβc := berlinKacCriticalBeta_toReal_pos 3 le_rfl
  exact berlinKac_torus_freeEnergy_limit_variational 3 le_rfl _ (by linarith) (by linarith)

/-- Non-vacuity of the condensed corollary at `β = β_c`. -/
example : ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap 3 L) (m L) =
      (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) * (berlinKacCriticalBeta 3).toReal) ∧
    Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap 3 L) (berlinKacCriticalBeta 3).toReal
        (m L) / (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy 3 (berlinKacCriticalBeta 3).toReal)) :=
  berlinKac_torus_condensed_limit_variational 3 le_rfl _ le_rfl

end NonAnalyticity

end Coelestis.CriticalPhenomena.Test
