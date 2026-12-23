import CoelestisStatements.CriticalPhenomena.BerlinKacHighTemperature

/-!
# CP-19 · Berlin–Kac spherical model: critical inverse temperature, finite iff `d > 2`

**Theory.** For the nearest-neighbour spherical model on `ℤ^d` in the conventions of
`BerlinKacHighTemperature` (CP-58), the continuum symbol on the unit cube `[0,1)^d` is
`g(x) = ∑ⱼ (1 - cos (2π xⱼ))` (`bkCubeGap`) and the infinite-volume spherical (saddle-point)
equation for the mass `m* > 0` is `∫_{[0,1)^d} (m* + g)⁻¹ = β`. The Berlin–Kac critical inverse
temperature is

`β_c(d) = ∫_{[0,1)^d} g⁻¹ ∈ [0, ∞]`   (`berlinKacCriticalBeta`, a Lebesgue integral in `ℝ≥0∞`).

We prove:

* `berlinKacCriticalBeta_eq_iSup`, `berlinKacCubeResolvent_tendsto`,
  `berlinKac_cube_resolvent_tendsto_criticalBeta`: `β_c = sup_{u>0} ∫ (u + g)⁻¹ =
  lim_{u→0+} ∫ (u + g)⁻¹` (monotone convergence);
* `berlinKacCriticalBeta_lt_top_iff`: `β_c(d) < ∞ ↔ 2 < d` (Berlin–Kac infrared criterion);
* `berlinKac_cube_resolvent_strictAntiOn`, `berlinKac_cube_mass_unique`: the resolvent
  `u ↦ ∫ (u + g)⁻¹` is strictly decreasing on `(0, ∞)`, so the root `m*` is unique;
* `berlinKac_cube_mass_exists_iff`: for `β > 0`, a root `m* > 0` exists iff `β < β_c`
  (in `ℝ≥0∞`); hence for `d ≤ 2` it exists for every `β > 0`
  (`berlinKac_cube_mass_exists_lowDim`) and for `d ≥ 3` exactly for `β < β_c < ∞`
  (`berlinKac_cube_mass_exists_iff_highDim`); no root exists for `β ≥ β_c`
  (`berlinKac_no_mass_of_criticalBeta_le`);
* `berlinKac_torus_freeEnergy_limit_of_lt_criticalBeta`, `…_lowDim`, `…_highDim`: combined with
  CP-58's `berlinKac_torus_freeEnergy_limit`, the Berlin–Kac free energy formula holds for every
  `β > 0` when `d ∈ {1, 2}` and for every `β < β_c` when `d ≥ 3`;
* `berlinKac_phaseTransition_iff`: **the reading of "phase transition iff `d > 2`" proved here.**
  There is a finite `β_c > 0` such that, for every `β > 0`, the spherical equation has a positive
  root exactly when `β < β_c`, if and only if `d > 2`.

**Reading.** "Phase transition" here means the existence of a finite critical inverse
temperature that separates the uncondensed regime (positive root `m*`, where CP-58 gives the
thermodynamic limit of the free energy) from the regime `β ≥ β_c` where the infinite-volume
spherical equation has no positive root. The free energy in the condensed regime
(`d ≥ 3`, `β ≥ β_c`), its non-analyticity at `β_c`, the spontaneous magnetisation and the
critical exponents are **not covered**.

**Proof sketch.** Monotone convergence (`lintegral_tendsto_of_tendsto_of_monotone`) along
`u = 1/(n+1)` gives the supremum formula; antitonicity in `u` gives the one-sided limit. For
the criterion, `g` is `ℤ^d`-periodic, so `[0,1)^d` and its translate `[-1/2,1/2)^d` are both
fundamental domains of `ℤ^d` (`ZSpan.isAddFundamentalDomain`) and give the same integral.
On `[-1/2,1/2]^d` the comparison `8 ‖x‖² ≤ g(x) ≤ 2π² d ‖x‖²` (sup norm; `1 - cos t ≥ 2t²/π²`
for `|t| ≤ π` and `1 - cos t ≤ t²/2`) reduces finiteness to integrability of `‖x‖⁻²` near the
origin, which polar coordinates (`integrableOn_fun_norm_addHaar`) turn into integrability of
`r^(d-3)` on `(0, r₀)`, i.e. `d > 2`. The existence statements use CP-58's intermediate-value
lemma `berlinKac_cube_mass_exists` and the supremum formula; uniqueness uses
`(u + g)⁻¹ - (v + g)⁻¹ ≥ (v - u)/((u + 2d)(v + 2d))`.

**Assumptions.** `β > 0`; `d ≥ 1` where CP-58's free-energy limit is invoked; the symbol at the
origin, where `g = 0`, is inverted in `ℝ≥0∞` (value `∞`, a null set when `d ≥ 1`).

Catalogue: CP-19 (critical inverse temperature; uncondensed phase for all `β` iff `d ≤ 2`).
-/

open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal Pointwise

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The resolvent `R_d(u) = ∫_{[0,1)^d} (u + g)⁻¹` as a Lebesgue integral in `[0, ∞]`. -/
noncomputable def berlinKacCubeResolvent (d : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in bkCube d, (ENNReal.ofReal (u + bkCubeGap x))⁻¹

/-- The Berlin–Kac critical inverse temperature `β_c(d) = ∫_{[0,1)^d} g⁻¹ ∈ [0, ∞]`. -/
noncomputable def berlinKacCriticalBeta (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in bkCube d, (ENNReal.ofReal (bkCubeGap x))⁻¹

section Resolvent

variable (d : ℕ)

lemma measurable_bkCubeGap : Measurable (bkCubeGap (d := d)) := by
  sorry

lemma berlinKacCubeResolvent_zero : berlinKacCubeResolvent d 0 = berlinKacCriticalBeta d := by
  sorry

lemma berlinKacCubeResolvent_antitone : Antitone (berlinKacCubeResolvent d) := by
  sorry

/-- For `u > 0` the Lebesgue resolvent is the (finite) Bochner resolvent. -/
lemma berlinKacCubeResolvent_eq_ofReal {u : ℝ} (hu : 0 < u) :
    berlinKacCubeResolvent d u = ENNReal.ofReal (∫ x in bkCube d, (u + bkCubeGap x)⁻¹) := by
  sorry

/-- Lower bound `(u + 2d)⁻¹ ≤ ∫ (u + g)⁻¹`. -/
lemma berlinKac_cube_resolvent_ge {u : ℝ} (hu : 0 < u) :
    (u + 2 * d)⁻¹ ≤ ∫ x in bkCube d, (u + bkCubeGap x)⁻¹ := by
  sorry

/-- **Monotone convergence.** `β_c = sup_{u > 0} ∫ (u + g)⁻¹`. -/
theorem berlinKacCriticalBeta_eq_iSup :
    berlinKacCriticalBeta d = ⨆ u > (0 : ℝ), berlinKacCubeResolvent d u := by
  sorry

/-- **One-sided limit.** `∫ (u + g)⁻¹ → β_c` as `u → 0+` (in `[0, ∞]`). -/
theorem berlinKacCubeResolvent_tendsto :
    Tendsto (berlinKacCubeResolvent d) (𝓝[>] 0) (𝓝 (berlinKacCriticalBeta d)) := by
  sorry

/-- The same limit for the real resolvent `∫ (u + g)⁻¹`, embedded in `[0, ∞]`. -/
theorem berlinKac_cube_resolvent_tendsto_criticalBeta :
    Tendsto (fun u : ℝ => ENNReal.ofReal (∫ x in bkCube d, (u + bkCubeGap x)⁻¹)) (𝓝[>] 0)
      (𝓝 (berlinKacCriticalBeta d)) := by
  sorry

/-- `β_c > 0`. -/
theorem berlinKacCriticalBeta_pos : 0 < berlinKacCriticalBeta d := by
  sorry

/-- **Strict monotonicity.** `u ↦ ∫ (u + g)⁻¹` is strictly decreasing on `(0, ∞)`. -/
theorem berlinKac_cube_resolvent_strictAntiOn :
    StrictAntiOn (fun u : ℝ => ∫ x in bkCube d, (u + bkCubeGap x)⁻¹) (Ioi 0) := by
  sorry

/-- **Uniqueness of the limiting mass.** -/
theorem berlinKac_cube_mass_unique {β m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ : ∫ x in bkCube d, (m₁ + bkCubeGap x)⁻¹ = β)
    (h₂ : ∫ x in bkCube d, (m₂ + bkCubeGap x)⁻¹ = β) : m₁ = m₂ := by
  sorry

/-- **Existence criterion.** For `β > 0` the limiting spherical equation has a positive root iff
`β < β_c` (comparison in `[0, ∞]`). -/
theorem berlinKac_cube_mass_exists_iff {β : ℝ} (hβ : 0 < β) :
    (∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) ↔
      ENNReal.ofReal β < berlinKacCriticalBeta d := by
  sorry

/-- **No root at or below the critical temperature.** If `β ≥ β_c` there is no positive root. -/
theorem berlinKac_no_mass_of_criticalBeta_le {β : ℝ} (hβ : 0 < β)
    (hβc : berlinKacCriticalBeta d ≤ ENNReal.ofReal β) :
    ¬ ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β := by
  sorry

end Resolvent

section Infrared

variable {d : ℕ}

/-- **Berlin–Kac infrared criterion.** `β_c(d) = ∫_{[0,1)^d} g⁻¹` is finite iff `d > 2`. -/
theorem berlinKacCriticalBeta_lt_top_iff (d : ℕ) : berlinKacCriticalBeta d < ∞ ↔ 2 < d := by
  sorry

theorem berlinKacCriticalBeta_eq_top_iff (d : ℕ) : berlinKacCriticalBeta d = ∞ ↔ d ≤ 2 := by
  sorry

end Infrared

section Consequences

/-- **Low dimensions.** For `d ≤ 2` the limiting spherical equation has a (unique) positive
root for every `β > 0`: there is no finite critical temperature. -/
theorem berlinKac_cube_mass_exists_lowDim (d : ℕ) (hd : d ≤ 2) {β : ℝ} (hβ : 0 < β) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β := by
  sorry

/-- **High dimensions.** For `d ≥ 3`, `β_c` is a finite positive real and a positive root exists
iff `β < β_c`. -/
theorem berlinKac_cube_mass_exists_iff_highDim (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) :
    (∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) ↔
      β < (berlinKacCriticalBeta d).toReal := by
  sorry

theorem berlinKacCriticalBeta_toReal_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < (berlinKacCriticalBeta d).toReal := by
  sorry

/-- **CP-58 below the critical temperature.** If `0 < β < β_c` (in `[0, ∞]`) the positive root
exists and the Berlin–Kac free energy limit holds. -/
theorem berlinKac_torus_freeEnergy_limit_of_lt_criticalBeta (d : ℕ) (hd : 1 ≤ d) (β : ℝ)
    (hβ : 0 < β) (hβc : ENNReal.ofReal β < berlinKacCriticalBeta d) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) := by
  sorry

/-- **`d ∈ {1, 2}`: uncondensed at every temperature.** For every `β > 0` the Berlin–Kac free
energy limit holds with the unique positive root `m*`. -/
theorem berlinKac_torus_freeEnergy_limit_lowDim (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (β : ℝ)
    (hβ : 0 < β) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) := by
  sorry

/-- **`d ≥ 3`: the whole high-temperature phase.** For every `0 < β < β_c < ∞` the Berlin–Kac
free energy limit holds. -/
theorem berlinKac_torus_freeEnergy_limit_highDim (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) :
    ∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) := by
  sorry

/-- **Berlin–Kac: a finite critical temperature exists iff `d > 2`.** There is a real
`β_c > 0` such that for every `β > 0` the infinite-volume spherical equation
`∫_{[0,1)^d} (m + g)⁻¹ = β` has a positive root exactly when `β < β_c`, if and only if `d > 2`
(then `β_c = ∫ g⁻¹`). -/
theorem berlinKac_phaseTransition_iff (d : ℕ) :
    (∃ βc : ℝ, 0 < βc ∧ ∀ β : ℝ, 0 < β →
      ((∃ ms : ℝ, 0 < ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) ↔ β < βc)) ↔ 2 < d := by
  sorry

end Consequences

/-!
## CP-59.18–CP-59.28 · Non-analytic limiting free energy at `β_c` for `d ≥ 3`

Merged from the former module `BerlinKacNonAnalyticity` (written by Claude Opus 5.5 medium).
With `F_β(u) = β u - ∫ log (u + g)` (`berlinKacLimitAction`, CP-58) and `β_c = ∫ g⁻¹`, the
**limiting variational free energy** is `ψ_d(β) = inf_{u ≥ 0} F_β(u)`
(`berlinKacVariationalFreeEnergy`). For `d ≥ 3` we prove: `g > 0` a.e. on the cube, `g⁻¹` and
`log g` are integrable and `∫ g⁻¹ = β_c`; (i) `ψ_d(β) = -∫ log g` for `β ≥ β_c`; the infimum is
attained at the positive spherical root `m*` when it exists; (ii) `ψ_d(β) < -∫ log g` for
`0 < β < β_c`; (iii) no analytic germ at `β_c` agrees with `a ψ_d + b` (`a, b` analytic,
`a(β_c) ≠ 0`), in particular for the free energy per site `-(ψ_d/2 + log (2π/β)/2)/β`; and
`ψ_d` is the limit of the per-site hard-constraint log-partition function (up to
`log (2π/β)/2`) for `0 < β < β_c` and of the per-site torus saddle action for `β ≥ β_c`.

**Proof sketch.** The integrated logarithmic tangent inequality (`berlinKac_integrated_tangent`,
CP-56) at `b = g`, `b = m* + g` and `b = m*/2 + g`; the identity principle
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) for (iii); `β_c < ∞` for `d ≥ 3` gives
`g > 0` a.e. and `|log g| ≤ 2d + g⁻¹`.

**Not covered.** The thermodynamic limit of the hard-constraint free energy in the condensed
phase `β ≥ β_c`, so non-analyticity is proved for the limiting variational free energy and
transfers to the physical free energy only through the uncondensed-phase identification; the
order of the transition and critical exponents; analyticity of `ψ_d` for `d ≤ 2`; the
real-space matrix form. `ψ_d` uses Lean's `Real.log 0 = 0` on the null set `{g = 0}`.
-/

/-- The limiting variational free energy `ψ_d(β) = inf_{u ≥ 0} (β u - ∫_{[0,1)^d} log (u + g))`. -/
noncomputable def berlinKacVariationalFreeEnergy (d : ℕ) (β : ℝ) : ℝ :=
  ⨅ u : Set.Ici (0 : ℝ), berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u

section Integrability

variable (d : ℕ)

/-- For `d ≥ 3` the symbol is positive almost everywhere on the cube. -/
theorem berlinKac_cube_gap_pos_ae (hd : 3 ≤ d) :
    ∀ᵐ x ∂volume.restrict (bkCube d), 0 < bkCubeGap x := by
  sorry

/-- For `d ≥ 3`, `g⁻¹` is integrable on the cube. -/
theorem berlinKac_cube_integrable_inv_gap (hd : 3 ≤ d) :
    IntegrableOn (fun x : Fin d → ℝ => (bkCubeGap x)⁻¹) (bkCube d) := by
  sorry

/-- For `d ≥ 3`, `∫ g⁻¹ = β_c` as a real number. -/
theorem berlinKac_cube_integral_inv_gap (hd : 3 ≤ d) :
    ∫ x in bkCube d, (bkCubeGap x)⁻¹ = (berlinKacCriticalBeta d).toReal := by
  sorry

/-- For `d ≥ 3`, `log g` is integrable on the cube (`|log g| ≤ 2d + g⁻¹`). -/
theorem berlinKac_cube_integrable_log_gap (hd : 3 ≤ d) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (bkCubeGap x)) (bkCube d) := by
  sorry

end Integrability

section Variational

variable (d : ℕ)

/-- **(i) Condensed side.** For `d ≥ 3` and `β ≥ β_c`, `ψ_d(β) = -∫ log g`. -/
theorem berlinKac_variationalFreeEnergy_eq_of_criticalBeta_le (hd : 3 ≤ d) {β : ℝ}
    (hβ : (berlinKacCriticalBeta d).toReal ≤ β) :
    berlinKacVariationalFreeEnergy d β = -∫ x in bkCube d, Real.log (bkCubeGap x) := by
  sorry

/-- **The infimum is attained at the spherical root.** For `d ≥ 3`, if `m* > 0` solves
`∫ (m* + g)⁻¹ = β`, then `ψ_d(β) = F_β(m*)`. -/
theorem berlinKac_variationalFreeEnergy_eq_root (hd : 3 ≤ d) {β ms : ℝ} (hms : 0 < ms)
    (hI : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) :
    berlinKacVariationalFreeEnergy d β =
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms := by
  sorry

/-- **(ii) Uncondensed side.** For `d ≥ 3` and `0 < β < β_c`, `ψ_d(β) < -∫ log g`. -/
theorem berlinKac_variationalFreeEnergy_lt (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) :
    berlinKacVariationalFreeEnergy d β < -∫ x in bkCube d, Real.log (bkCubeGap x) := by
  sorry

end Variational

section NonAnalytic

variable (d : ℕ)

/-- **(iii) Non-analyticity at `β_c`.** For `d ≥ 3`, for any functions `a, b` analytic at
`β_c` with `a(β_c) ≠ 0`, no function analytic at `β_c` agrees with `a ψ_d + b` on a
neighbourhood of `β_c`. With `a = 1`, `b = 0`: `ψ_d` is not real-analytic at `β_c`. -/
theorem berlinKac_variationalFreeEnergy_not_analyticAt (hd : 3 ≤ d) (a b : ℝ → ℝ)
    (ha : AnalyticAt ℝ a (berlinKacCriticalBeta d).toReal)
    (hb : AnalyticAt ℝ b (berlinKacCriticalBeta d).toReal)
    (ha0 : a (berlinKacCriticalBeta d).toReal ≠ 0) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal]
        fun β => a β * berlinKacVariationalFreeEnergy d β + b β := by
  sorry

/-- **The free energy per site is not analytic at `β_c`.** For `d ≥ 3`,
`f(β) = -(ψ_d(β)/2 + log (2π/β)/2)/β` admits no analytic germ at `β_c`. -/
theorem berlinKac_freeEnergyDensity_not_analyticAt (hd : 3 ≤ d) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal]
        fun β => -(berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2) / β := by
  sorry

end NonAnalytic

section Thermodynamic

variable (d : ℕ)

/-- **Uncondensed phase: `ψ_d` is the hard-constraint free energy.** For `d ≥ 3` and
`0 < β < β_c`, the per-site log-partition function of the hard spherical constraint on the
periodic hypercube converges to `ψ_d(β)/2 + log (2π/β)/2`. -/
theorem berlinKac_torus_freeEnergy_limit_variational (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβc : β < (berlinKacCriticalBeta d).toReal) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  sorry

/-- **Condensed phase: `ψ_d` is the limit of the torus saddle action.** For `d ≥ 3` and
`β ≥ β_c`, the per-site CP-44 saddle action converges to `ψ_d(β) = -∫ log g` (CP-57 with its
positivity and integrability hypotheses discharged). -/
theorem berlinKac_torus_condensed_limit_variational (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) :
    ∃ m : ℕ → ℝ, (∀ L, 0 < m L ∧ berlinKacResolvent (berlinKacTorusGap d L) (m L) =
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β) ∧
      Tendsto (fun L => berlinKacSaddleAction (berlinKacTorusGap d L) β (m L) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacVariationalFreeEnergy d β)) := by
  sorry

end Thermodynamic

end Coelestis.CriticalPhenomena
