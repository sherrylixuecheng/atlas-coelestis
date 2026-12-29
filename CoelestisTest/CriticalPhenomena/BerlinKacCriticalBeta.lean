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

-- ==== appended: R-CP19 (Claude Opus 5.5 medium, 2026-12-26) ====

section CondensedPhase

open scoped Topology

/-- Known answer: the origin lies in the ball of squared radius `0`. -/
example : (0 : Fin 2 → ℝ) ∈ bkSqBall (Fin 2) 0 := by
  simp [bkSqBall]

/-- Known answer: the point `(1, 1)` has `∑ yⱼ² = 2`, so it lies outside the ball of squared
radius `1` and inside the ball of squared radius `2`. -/
example : (fun _ => 1 : Fin 2 → ℝ) ∉ bkSqBall (Fin 2) 1 ∧
    (fun _ => 1 : Fin 2 → ℝ) ∈ bkSqBall (Fin 2) 2 := by
  simp [bkSqBall]; norm_num

/-- Non-vacuity of the finite-volume condensed bound: two modes with couplings `(0, -1)`, zero
mode `0`, `Λ = 1`, `δ = 1/4`, `z = 200`. The non-zero-mode resolvent is `1/201 ≤ N (1 - 2δ) = 1`
and `2 exp (-δ² z N / 16) = 2 exp (-25/16) ≤ 1`, so all hypotheses hold and the theorem yields
`Z_hard > 0`. -/
example : 0 < berlinKacHardPartition (![0, -1] : Fin 2 → ℝ) := by
  refine (berlinKacHard_log_ge_condensed ![0, -1] 0 1 (1 / 4) 200 rfl
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp) (by norm_num)
    (by norm_num) (by norm_num) (by simp) (by simp [Fin.sum_univ_two]; norm_num) ?_).1
  have h := Real.add_one_le_exp ((1 / 4 : ℝ) ^ 2 * 200 * 2 / 16)
  have hpos := Real.exp_pos ((1 / 4 : ℝ) ^ 2 * 200 * 2 / 16)
  rw [show ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 by simp, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one hpos]
  nlinarith

/-- Non-vacuity: `β = β_c` in three dimensions satisfies the hypotheses of the condensed-phase
free-energy limit. -/
example : Tendsto (fun L : ℕ =>
      (Real.log (berlinKacHardPartition (fun k : Fin 3 → Fin (L + 1) =>
          -((berlinKacCriticalBeta 3).toReal * berlinKacTorusGap 3 L k))) +
        (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin 3 → Fin (L + 1)))) /
        (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
    (𝓝 ((-∫ x in bkCube 3, Real.log (bkCubeGap x)) / 2 +
      Real.log (2 * π / (berlinKacCriticalBeta 3).toReal) / 2)) :=
  berlinKac_torus_freeEnergy_limit_condensed 3 le_rfl _ le_rfl

/-- Non-vacuity of the physical non-analyticity statement: the hypothesis on `F` is met by the
Berlin–Kac formula (CP-19 for all `β > 0`). -/
example : ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta 3).toReal ∧
    f =ᶠ[𝓝 (berlinKacCriticalBeta 3).toReal]
      fun β => -(berlinKacVariationalFreeEnergy 3 β / 2 + Real.log (2 * π / β) / 2) / β :=
  berlinKac_physicalFreeEnergy_not_analyticAt 3 le_rfl _
    fun β hβ => berlinKac_torus_freeEnergy_limit_all 3 le_rfl β hβ

end CondensedPhase

/-! ### Real-space nearest-neighbour form on the torus (CP-19) -/

section RealSpace

open scoped Topology

/-- Known answer: on the ring `ℤ/3` (`d = 1`, `L = 2`) site `1` is the right neighbour of
site `0` and not its left neighbour (`0 - 1 = 2`), so the coupling entry is `1`. -/
example : berlinKacTorusNN 1 2 (fun _ => 0) (fun _ => 1) = 1 := by
  have h1 : ((fun _ => 1) : Fin 1 → Fin 3) = (fun _ => 0) + Pi.single 0 1 := by decide
  have h2 : ((fun _ => 1) : Fin 1 → Fin 3) ≠ (fun _ => 0) - Pi.single 0 1 := by decide
  simp only [berlinKacTorusNN, Fin.sum_univ_one]
  rw [ite_eq_left h1, ite_eq_right h2]
  norm_num

/-- Known answer: on `ℤ/2` the left and right neighbours of `0` coincide, so the entry is `2`. -/
example : berlinKacTorusNN 1 1 (fun _ => 0) (fun _ => 1) = 2 := by
  have h1 : ((fun _ => 1) : Fin 1 → Fin 2) = (fun _ => 0) + Pi.single 0 1 := by decide
  have h2 : ((fun _ => 1) : Fin 1 → Fin 2) = (fun _ => 0) - Pi.single 0 1 := by decide
  simp only [berlinKacTorusNN, Fin.sum_univ_one]
  rw [ite_eq_left h1, ite_eq_left h2]
  norm_num

/-- Non-vacuity of the real-space identity: an instance in `d = 3` on the `2 × 2 × 2` torus. -/
example : berlinKacTorusNNPartition 3 1 1 =
    Real.exp ((Fintype.card (Fin 3 → Fin 2) : ℝ) * 1 * 3) *
      berlinKacHardPartition (fun k : Fin 3 → Fin 2 => -(2 * 1 * berlinKacTorusGap 3 1 k)) :=
  berlinKac_torus_nn_partition_eq 3 1 1

/-- Known answer for the real-space free energy: at `β = β_c` (so `2β ≥ β_c`) the limit is
`3β - (∫ log g)/2 + log (2π/(2β))/2`. -/
example : Tendsto (fun L : ℕ =>
      (Real.log (berlinKacTorusNNPartition 3 L (berlinKacCriticalBeta 3).toReal) +
        (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin 3 → Fin (L + 1)))) /
        (Fintype.card (Fin 3 → Fin (L + 1)) : ℝ)) atTop
    (𝓝 ((berlinKacCriticalBeta 3).toReal * 3 +
      ((-∫ x in bkCube 3, Real.log (bkCubeGap x)) / 2 +
        Real.log (2 * π / (2 * (berlinKacCriticalBeta 3).toReal)) / 2))) := by
  have hpos := berlinKacCriticalBeta_toReal_pos 3 le_rfl
  have h := berlinKac_torus_nn_freeEnergy_limit 3 le_rfl _ hpos
  rwa [berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le 3 le_rfl (by linarith),
    show ((3 : ℕ) : ℝ) = 3 by norm_num] at h

end RealSpace

/-! ### Analyticity of the free energy for `d = 1, 2` (CP-19) -/

section LowDimAnalytic

open scoped Topology

/-- Non-vacuity in `d = 2`: the thermodynamic limit (CP-59.8) supplies `F`, so the theorem
applies and the free energy is analytic at `β = 1`. -/
example : AnalyticAt ℝ (fun β : ℝ => limUnder atTop (fun L : ℕ =>
    (Real.log (berlinKacHardPartition
        (fun k : Fin 2 → Fin (L + 1) => -(β * berlinKacTorusGap 2 L k))) +
      (Fintype.card (Fin 2 → Fin (L + 1)) : ℝ) / 2 *
        Real.log (Fintype.card (Fin 2 → Fin (L + 1)))) /
      (Fintype.card (Fin 2 → Fin (L + 1)) : ℝ))) 1 :=
  (berlinKac_freeEnergy_analyticAt_lowDim 2 (by norm_num) le_rfl _ (fun β hβ => by
    obtain ⟨_, _, _, h⟩ := berlinKac_torus_freeEnergy_limit_lowDim 2 (by norm_num) le_rfl β hβ
    beta_reduce; rw [h.limUnder_eq]; exact h) one_pos).1

/-- Non-vacuity in `d = 1` for the physical free energy per site `-F β / β` at `β = 1/2`. -/
example : AnalyticAt ℝ (fun b : ℝ => -(limUnder atTop (fun L : ℕ =>
    (Real.log (berlinKacHardPartition
        (fun k : Fin 1 → Fin (L + 1) => -(b * berlinKacTorusGap 1 L k))) +
      (Fintype.card (Fin 1 → Fin (L + 1)) : ℝ) / 2 *
        Real.log (Fintype.card (Fin 1 → Fin (L + 1)))) /
      (Fintype.card (Fin 1 → Fin (L + 1)) : ℝ))) / b) (1 / 2) :=
  (berlinKac_freeEnergy_analyticAt_lowDim 1 le_rfl (by norm_num) _ (fun β hβ => by
    obtain ⟨_, _, _, h⟩ := berlinKac_torus_freeEnergy_limit_lowDim 1 le_rfl (by norm_num) β hβ
    beta_reduce; rw [h.limUnder_eq]; exact h) (by norm_num)).2

/-- Known answer (contrast with `d = 3`): the low-dimensional hypothesis `β_c = ∞` holds exactly
for `d ≤ 2`, so the analytic theorem cannot be applied at `d = 3`. -/
example : berlinKacCriticalBeta 2 = ⊤ ∧ berlinKacCriticalBeta 3 ≠ ⊤ :=
  ⟨(berlinKacCriticalBeta_eq_top_iff 2).2 le_rfl,
    fun h => by have := (berlinKacCriticalBeta_eq_top_iff 3).1 h; omega⟩

end LowDimAnalytic

end Coelestis.CriticalPhenomena.Test
