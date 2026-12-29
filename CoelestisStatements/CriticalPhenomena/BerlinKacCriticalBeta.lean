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

**Not covered.** (The condensed-phase hard-constraint free energy and the non-analyticity of the
physical free energy, the real-space nearest-neighbour form and the analyticity of the physical
free energy for `d = 1, 2` are proved in the R-CP19 block appended at the end of this file.) The
order of the transition and critical exponents; analyticity of `ψ_d` itself for `d ≤ 2`.
`ψ_d` uses Lean's `Real.log 0 = 0` on the null set `{g = 0}`.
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

-- ==== appended: R-CP19 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### Condensed phase: the hard-constraint free energy for `β ≥ β_c` (CP-19)

**Version proved.** Periodic hypercube `(ℤ/(L+1))^d`, `d ≥ 3`, couplings `-β g_L(k)` in
Fourier-diagonal form (the CP-58 conventions), hard constraint on the unit sphere with
Mathlib's surface measure. For `β ≥ β_c = ∫ g⁻¹`,
`(log Z_L + (N/2) log N)/N → -∫ log g / 2 + log (2π/β)/2` (`berlinKac_torus_freeEnergy_limit_condensed`);
with CP-59.27 this gives the Berlin–Kac formula `ψ_d(β)/2 + log (2π/β)/2` at every `β > 0`
(`berlinKac_torus_freeEnergy_limit_all`), and the physical free energy per site is not
real-analytic at `β_c` (`berlinKac_physicalFreeEnergy_not_analyticAt`).

**Proof sketch.** Upper bound: the exponential-tilt bound of CP-54 needs no saddle, so for every
fixed mass `u > 0` the per-site free energy is at most `F(u)/2 + log (2π/β)/2` up to mesh and
shell-width errors (`berlinKac_torus_hard_upper`); `F(u) ≤ βu - ∫ log g`. Lower bound: the zero
mode `k = 0` carries no coupling, so integrating it first over the shell gives a slice of length
`≥ δ√N/2` for every non-zero-mode configuration in the ball `∑ yⱼ² ≤ N(1-δ)`
(`berlinKacShellPartition_ge_slice`); a Chernoff bound with precisions `βu + β g_k ≥ βu` shows
that this ball carries all but `exp (-δ² βu N/16)` of the Gaussian mass once
`∫ (u + g)⁻¹ < β (1 - 2δ)` (`bk_gauss_ball_ge`), which holds for small `δ` because
`∫ (u + g)⁻¹ < β_c ≤ β`. Finally `∫ log (u + g) ≤ ∫ log g + u β_c` and `u, δ → 0`.

**Assumptions.** `d ≥ 3`, `β ≥ β_c` (finite by CP-59.3). No saddle, gap or root hypothesis.

**Real-space form.** `berlinKac_torus_nn_partition_eq` identifies the hard-sphere integral of the
real-space nearest-neighbour coupling `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` on the torus with
`exp (N β d)` times the Fourier-diagonal integral at couplings `-2β g_L(k)`: the complex Fourier
characters `exp (2πi k·x/(L+1))` diagonalise the coupling matrix (orthogonality from
`AddChar.sum_eq_ite` on `ZMod (L+1)`), so it has the characteristic polynomial, hence the
eigenvalues, of `diag (2β (d - g_L(k)))`, and the sphere-rotation invariance theorem
`berlinKacHard_matrix_eq` (CP-55.11) turns both into the eigenvalue form.

**Analyticity for `d = 1, 2`.** `R(u) = ∫ (u + g)⁻¹` and `∫ log (u + g)` extend holomorphically to
`Re u > 0` (differentiation under the integral sign), hence are real-analytic on `u > 0`, and
`R' < 0`; for `d ≤ 2` every `β > 0` is `R(m*)` with a unique `m* > 0`, and the free-energy limit
composed with `R` is `(R u · u - ∫ log (u + g))/2 + log (2π/R u)/2`, so the analytic inverse
function theorem (`analyticAt_comp_iff_of_deriv_ne_zero`) gives analyticity of the limit.

**Not covered.** The infinite-lattice limit along other exhaustions; analyticity of `ψ_d` itself
for `d ≤ 2` (that needs `log g` integrable on the cube in `d = 1, 2`, so that the infimum over
`u ≥ 0` is attained at `m*`); critical exponents; magnetisation.
-/

/-- The closed ball `∑ yⱼ² ≤ R` of `κ → ℝ`. -/
def bkSqBall (κ : Type*) [Fintype κ] (R : ℝ) : Set (κ → ℝ) :=
  {y | ∑ j, y j ^ 2 ≤ R}

/-- Real-space nearest-neighbour coupling matrix on the periodic torus `(ℤ/(L+1))^d`:
`K x y = ∑ⱼ ([y = x + eⱼ] + [y = x - eⱼ])`, so that `sᵀ K s = 2 ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}`. -/
def berlinKacTorusNN (d L : ℕ) :
    Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) ℝ :=
  fun x y => ∑ j, ((if y = x + Pi.single j 1 then 1 else 0) +
    (if y = x - Pi.single j 1 then 1 else 0))

/-- Hard spherical-constraint partition integral of the real-space nearest-neighbour model on
the torus: `∫_{‖ω‖=1} exp (N β ∑ₓ ∑ⱼ ωₓ ω_{x+eⱼ}) dσ(ω)`, `N = (L+1)^d`. With `s = √N ω` the
exponent is the Berlin–Kac `β ∑_{⟨xy⟩} sₓ s_y` on `∑ sₓ² = N`. -/
noncomputable def berlinKacTorusNNPartition (d L : ℕ) (β : ℝ) : ℝ :=
  ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
    Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β *
      ∑ x, ∑ j, (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) x *
        (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) (x + Pi.single j 1))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin d → Fin (L + 1)))).toSphere

section CondensedFinite

/-- **Gaussian mass of a ball (Chernoff).** With precisions `z - lam j ≥ z > 0` whose inverse
sum is at most `N (1 - 2δ)`, the ball `∑ yⱼ² ≤ N (1 - δ)` carries the weight
`exp (½ ∑ lam y²)` at least `(1 - exp (-δ² z N / 16))` times the Gaussian normalisation. -/
theorem bk_gauss_ball_ge {κ : Type*} [Fintype κ] (lam : κ → ℝ) (z N δ : ℝ)
    (hz : 0 < z) (hlam : ∀ j, lam j ≤ 0) (hN : 0 ≤ N) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : ∑ j, (z - lam j)⁻¹ ≤ N * (1 - 2 * δ)) :
    (1 - Real.exp (-(δ ^ 2 * z * N / 16))) * ∏ j, Real.sqrt (2 * π / (z - lam j)) ≤
      ∫ y in bkSqBall κ (N * (1 - δ)), Real.exp ((1 / 2) * ∑ j, lam j * y j ^ 2) := by
  sorry

end CondensedFinite

section Slice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Slicing off the zero mode.** If the coupling of the mode `i0` vanishes and all couplings
are nonpositive, integrating the zero-mode coordinate first gives
`Z_δ ≥ (δ √N / 2) ∫_{∑ yⱼ² ≤ N(1-δ)} exp (½ ∑_{j ≠ i0} λⱼ yⱼ²) dy`. -/
theorem berlinKacShellPartition_ge_slice (lam : ι → ℝ) (i0 : ι) (hlam0 : lam i0 = 0)
    (hlam : ∀ i, lam i ≤ 0) (δ : ℝ) (hδ0 : 0 < δ) :
    δ * √(Fintype.card ι : ℝ) / 2 *
        ∫ y in bkSqBall {i // i ≠ i0} ((Fintype.card ι : ℝ) * (1 - δ)),
          Real.exp ((1 / 2) * ∑ j : {i // i ≠ i0}, lam j * y j ^ 2) ≤
      berlinKacShellPartition lam δ := by
  sorry

end Slice

section HardBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Upper bound for every multiplier (no saddle needed).** For any `z` above every
coupling, `log Z_hard + (N/2) log N ≤ Φ(z) + (|z| + Λ) N δ / 2 + log N - log (2δ)`. -/
theorem berlinKacHard_log_le_action [Nonempty ι] (lam : ι → ℝ) (Λ δ z : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hz : ∀ i, lam i < z) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN2 : 2 ≤ Fintype.card ι) (hZ : 0 < berlinKacHardPartition lam) :
    Real.log (berlinKacHardPartition lam) +
        (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) ≤
      berlinKacGaussianAction lam z + (|z| + Λ) * (Fintype.card ι : ℝ) * δ / 2 +
        Real.log (Fintype.card ι) - Real.log (2 * δ) := by
  sorry

/-- **Condensed-phase lower bound.** If the mode `i0` has zero coupling, all couplings are
nonpositive with `|λᵢ| ≤ Λ`, and some `z > 0` gives non-zero-mode resolvent
`∑_{i ≠ i0} (z - λᵢ)⁻¹ ≤ N (1 - 2δ)` and `2 exp (-δ² z N / 16) ≤ 1`, then `Z_hard > 0` and
`log Z_hard + (N/2) log N` is at least the Gaussian action of the non-zero modes,
`∑_{i ≠ i0} log (2π/(z - λᵢ))/2`, minus `(Λ + 1) N δ / 2` and an `O(log (N/δ))` term. -/
theorem berlinKacHard_log_ge_condensed (lam : ι → ℝ) (i0 : ι) (Λ δ z : ℝ)
    (hlam0 : lam i0 = 0) (hlam : ∀ i, lam i ≤ 0) (hΛ : ∀ i, |lam i| ≤ Λ) (hz : 0 < z)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card ι)
    (hM : ∑ i, (z - lam i)⁻¹ - z⁻¹ ≤ (Fintype.card ι : ℝ) * (1 - 2 * δ))
    (hlarge : 2 * Real.exp (-(δ ^ 2 * z * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    0 < berlinKacHardPartition lam ∧
      (∑ i, Real.log (2 * π / (z - lam i)) / 2 - Real.log (2 * π / z) / 2) +
          Real.log (δ * √(Fintype.card ι : ℝ) / 2) - Real.log 2 -
          (Λ + 1) * (Fintype.card ι : ℝ) * δ / 2 + Real.log (Fintype.card ι) ≤
        Real.log (berlinKacHardPartition lam) +
          (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) := by
  sorry

end HardBounds

section TorusCondensed

variable (d : ℕ)

/-- **Torus upper bound at a fixed mass `u > 0`** (any phase): the per-site hard-sphere free
energy is at most `F(u)/2 + log (2π/β)/2` plus the mesh, shell-width and `log N / N` errors. -/
theorem berlinKac_torus_hard_upper (L : ℕ) (β u δ : ℝ) (hβ : 0 < β) (hu : 0 < u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)))
    (hZ : 0 < berlinKacHardPartition
      (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) :
    (Real.log (berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≤
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β u / 2 +
        Real.log (2 * π / β) / 2 + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u / 2 +
        (β * u + 2 * d * β) * δ / 2 +
        (Real.log (Fintype.card (Fin d → Fin (L + 1))) - Real.log (2 * δ)) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  sorry

/-- **Torus lower bound in the condensed regime.** If the resolvent of the limiting symbol at
mass `u > 0` plus the mesh error leaves room, `∫ (u + g)⁻¹ + ε/u² ≤ β (1 - 2δ)`, and
`2 exp (-δ² β u N / 16) ≤ 1`, then `Z_hard > 0` and the per-site hard-sphere free energy is at
least `(log (2π/β) - ∫ log (u + g))/2` minus the mesh and shell-width errors and an `O(1/N)`
term. The zero mode carries the condensate; no saddle and no gap are assumed. -/
theorem berlinKac_torus_hard_lower_condensed (L : ℕ) (β u δ : ℝ) (hβ : 0 < β) (hu : 0 < u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)))
    (hR : (∫ x in bkCube d, (u + bkCubeGap x)⁻¹) + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u ^ 2 ≤
      β * (1 - 2 * δ))
    (hlarge : 2 * Real.exp (-(δ ^ 2 * (β * u) *
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16)) ≤ 1) :
    0 < berlinKacHardPartition
        (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k)) ∧
      (Real.log (2 * π / β) - ∫ x in bkCube d, Real.log (u + bkCubeGap x)) / 2 -
          (d : ℝ) * (2 * π / (L + 1 : ℝ)) / u / 2 - (2 * d * β + 1) * δ / 2 +
          (Real.log (δ / 4) - Real.log (2 * π / (β * u)) / 2) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≤
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  sorry

end TorusCondensed

section CondensedLimit

variable (d : ℕ)

/-- **Eventual lower bound in the condensed phase.** For `d ≥ 3`, `β ≥ β_c` and `η > 0`,
eventually `Z_hard,L > 0` and the per-site hard-sphere free energy exceeds
`-∫ log g / 2 + log (2π/β)/2 - η`. -/
theorem berlinKac_torus_condensed_lower_eventually (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop,
      0 < berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k)) ∧
        (-∫ x in bkCube d, Real.log (bkCubeGap x)) / 2 + Real.log (2 * π / β) / 2 - η <
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  sorry

/-- **Eventual upper bound in the condensed phase.** -/
theorem berlinKac_torus_condensed_upper_eventually (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop,
      (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) <
        (-∫ x in bkCube d, Real.log (bkCubeGap x)) / 2 + Real.log (2 * π / β) / 2 + η := by
  sorry

/-- **CP-19, condensed phase.** For `d ≥ 3` and `β ≥ β_c = ∫ g⁻¹`, the per-site hard-sphere
log-partition function on the periodic hypercube converges to `-∫ log g / 2 + log (2π/β)/2`. -/
theorem berlinKac_torus_freeEnergy_limit_condensed (hd : 3 ≤ d) (β : ℝ)
    (hβc : (berlinKacCriticalBeta d).toReal ≤ β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 ((-∫ x in bkCube d, Real.log (bkCubeGap x)) / 2 + Real.log (2 * π / β) / 2)) := by
  sorry

/-- **CP-19, both phases (`d ≥ 3`).** For every `β > 0` the per-site hard-sphere
log-partition function on the periodic hypercube converges to `ψ_d(β)/2 + log (2π/β)/2`,
with `ψ_d(β) = inf_{u ≥ 0} (β u - ∫ log (u + g))` the Berlin–Kac variational free energy. -/
theorem berlinKac_torus_freeEnergy_limit_all (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  sorry

/-- **CP-19, non-analyticity of the physical free energy (`d ≥ 3`).** If `F β` is the
thermodynamic limit of the per-site hard-sphere log-partition function for every `β > 0`,
then the free energy per site `-F(β)/β` has no analytic germ at `β_c`. -/
theorem berlinKac_physicalFreeEnergy_not_analyticAt (hd : 3 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f (berlinKacCriticalBeta d).toReal ∧
      f =ᶠ[𝓝 (berlinKacCriticalBeta d).toReal] fun β => -F β / β := by
  sorry

end CondensedLimit

section RealSpace

open scoped Matrix

variable {d L : ℕ}

lemma berlinKacTorusNN_isHermitian : (berlinKacTorusNN d L).IsHermitian := by
  sorry

/-- **CP-19, real-space nearest-neighbour form on the torus.** On the periodic torus
`(ℤ/(L+1))^d` with `N = (L+1)^d` sites, the hard spherical-constraint integral with the
nearest-neighbour coupling `N β ∑ₓ ∑ⱼ ωₓ ω_{x+eⱼ}` (that is `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` with
`s = √N ω` on `∑ sₓ² = N`) equals `exp (N β d)` times the Fourier-diagonal integral with
couplings `-2β g_L(k)`. -/
theorem berlinKac_torus_nn_partition_eq (d L : ℕ) (β : ℝ) :
    berlinKacTorusNNPartition d L β =
      Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β * d) *
        berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(2 * β * berlinKacTorusGap d L k)) := by
  sorry

/-- **CP-19, real-space free energy (`d ≥ 3`).** For the real-space nearest-neighbour model on
the torus, the per-site log-partition function (with the surface-measure normalization
`(N/2) log N`) converges for every `β > 0` to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`; the
coupling `β ∑_{⟨xy⟩} sₓ s_y` corresponds to the Fourier couplings `-2β g_L(k)`. -/
theorem berlinKac_torus_nn_freeEnergy_limit (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacTorusNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (β * d + (berlinKacVariationalFreeEnergy d (2 * β) / 2 +
        Real.log (2 * π / (2 * β)) / 2))) := by
  sorry

end RealSpace

section LowDimAnalytic

variable (d : ℕ)

/-- **CP-19, analyticity for `d ≤ 2`.** In dimensions `d = 1, 2` let `F β` be the thermodynamic
limit of the per-site hard-sphere log-partition function on the torus for every `β > 0` (it
exists by CP-58/CP-59.8). Then `F` and the physical free energy per site `-F β / β` are
real-analytic at every `β > 0`: no phase transition at any positive temperature. -/
theorem berlinKac_freeEnergy_analyticAt_lowDim (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (F : ℝ → ℝ)
    (hF : ∀ β, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β)))
    {β : ℝ} (hβ : 0 < β) :
    AnalyticAt ℝ F β ∧ AnalyticAt ℝ (fun b => -F b / b) β := by
  sorry

end LowDimAnalytic

end Coelestis.CriticalPhenomena
