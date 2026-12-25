import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib

/-!
# MK-10 · Lifshitz–Slyozov–Wagner coarsening: growth law and cube law (statement)

**Theory.** Lifshitz and Slyozov (1961) and Wagner (1961): in a supersaturated matrix a population
of precipitates coarsens (Ostwald ripening). In the diffusion-controlled mean-field description a
particle of radius `r` exchanges solute with a matrix whose mean supersaturation corresponds to a
critical radius `r*`, and grows at

  `dr/dt = (A / r) (1 / r* − 1 / r)`   (`lswGrowthRate A rStar r`),

with a material constant `A > 0` (in LSW `A ∝ D γ c∞ V_m² / (k T)`, taken as input, not derived)
and `r* > 0`. Particles larger than `r*` grow, smaller ones shrink, and the growth rate as a
function of `r` is largest at `r = 2 r*`.

The cube law is the consequence of the LSW similarity ansatz: if the mean radius `r̄(t)` obeys
`d(r̄³)/dt = K` with a constant `K ≥ 0` (its value in the LSW asymptotic regime, and `r̄ = r*`, are
not derived or quoted here), then `r̄(t)³ = r̄₀³ + K t` and
`r̄(t)/t^(1/3) → K^(1/3)`.

**Statements.**
1. *Growth law*: for `A > 0`, `r* > 0`, `r > 0`, the rate is positive iff
   `r > r*`, negative iff `r < r*`, zero iff `r = r*`.
2. *Fastest growth*: for `A ≥ 0`, `r* ≠ 0`, `r ≠ 0`, the rate is at most its value
   `A / (4 r*²)` at `r = 2 r*`; for `A > 0`, `r* > 0`, `r > 0` this maximum is attained only at
   `r = 2 r*`.
3. *Cube law*: any `r̄` continuous on `[0, T]` with `d(r̄³)/dt = K` on
   `(0, T)` and `r̄(0) = r̄₀` satisfies `r̄(t)³ = r̄₀³ + K t` on `[0, T]`; if `r̄ ≥ 0` there, it equals
   `lswMeanRadius K r̄₀ t = (r̄₀³ + K t)^(1/3)`.
4. *Explicit solution and exponent*: `lswMeanRadius` solves `d(r̄³)/dt = K`
   wherever `r̄₀³ + K t > 0`, and `r̄(t) / t^(1/3) → K^(1/3)` as `t → ∞` for `K > 0`.

**Not covered.** The derivation of the growth law from the Gibbs–Thomson relation and quasi-static
diffusion (PT-01, CE-06); the LSW continuity equation for the size distribution, the self-similar
LSW distribution, its asymptotic stability, and the derivation of the LSW value of `K` and `r̄ = r*`; the
conservation of solute volume; Wagner's interface-controlled variant (`r̄² ∝ t`); finite volume
fraction corrections; the behaviour of a single particle's trajectory under the growth law.

Statements only, each proved by `sorry`; the proofs are in `Coelestis/Microstructure/LSWCoarsening.lean`.
Catalogue id MK-10.
-/

namespace Coelestis.Microstructure

open Real Set Filter Topology

/-- LSW mean-field growth rate of a particle of radius `r` in a matrix with critical radius
`rStar`: `dr/dt = (A / r) (1 / r* − 1 / r)`. -/
noncomputable def lswGrowthRate (A rStar r : ℝ) : ℝ := A / r * (1 / rStar - 1 / r)

/-- The cube-law mean radius `r̄(t) = (r̄₀³ + K t)^(1/3)`. -/
noncomputable def lswMeanRadius (K r₀ t : ℝ) : ℝ := (r₀ ^ 3 + K * t) ^ ((1 : ℝ) / 3)

/-- The growth rate in factored form `A (r − r*) / (r² r*)`. -/
theorem lswGrowthRate_eq {A rStar r : ℝ} (hrStar : rStar ≠ 0) (hr : r ≠ 0) :
    lswGrowthRate A rStar r = A * (r - rStar) / (r ^ 2 * rStar) := by
  sorry

/-- **Growth above the critical radius.** `dr/dt > 0` iff `r > r*`. -/
theorem lswGrowthRate_pos_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar) (hr : 0 < r) :
    0 < lswGrowthRate A rStar r ↔ rStar < r := by
  sorry

/-- **Shrinkage below the critical radius.** `dr/dt < 0` iff `r < r*`. -/
theorem lswGrowthRate_neg_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar) (hr : 0 < r) :
    lswGrowthRate A rStar r < 0 ↔ r < rStar := by
  sorry

/-- **Critical radius.** `dr/dt = 0` iff `r = r*`. -/
theorem lswGrowthRate_eq_zero_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar)
    (hr : 0 < r) : lswGrowthRate A rStar r = 0 ↔ r = rStar := by
  sorry

/-- **Maximal growth rate.** The growth rate never exceeds its value `A / (4 r*²)` at
`r = 2 r*`. -/
theorem lswGrowthRate_le_max {A rStar r : ℝ} (hA : 0 ≤ A) (hrStar : rStar ≠ 0) (hr : r ≠ 0) :
    lswGrowthRate A rStar r ≤ lswGrowthRate A rStar (2 * rStar) ∧
      lswGrowthRate A rStar (2 * rStar) = A / (4 * rStar ^ 2) := by
  sorry

/-- **Uniqueness of the fastest-growing radius.** For `A > 0` the maximal growth rate
is reached only at `r = 2 r*`. -/
theorem lswGrowthRate_eq_max_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar)
    (hr : 0 < r) :
    lswGrowthRate A rStar r = lswGrowthRate A rStar (2 * rStar) ↔ r = 2 * rStar := by
  sorry

/-- **Cube law.** If `d(r̄³)/dt = K` on `(0, T)`, `r̄` is continuous on `[0, T]` and
`r̄(0) = r̄₀`, then `r̄(t)³ = r̄₀³ + K t` on `[0, T]`. -/
theorem lsw_cube_law {K r₀ T : ℝ} (rbar : ℝ → ℝ)
    (hcont : ContinuousOn rbar (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => rbar s ^ 3) K t)
    (hinit : rbar 0 = r₀) :
    ∀ t ∈ Icc 0 T, rbar t ^ 3 = r₀ ^ 3 + K * t := by
  sorry

/-- The cube of the cube-law mean radius is `r̄₀³ + K t` wherever that is nonnegative. -/
theorem lswMeanRadius_cube {K r₀ t : ℝ} (hnonneg : 0 ≤ r₀ ^ 3 + K * t) :
    lswMeanRadius K r₀ t ^ 3 = r₀ ^ 3 + K * t := by
  sorry

/-- **Uniqueness of the cube-law radius.** A nonnegative solution of `d(r̄³)/dt = K`
on `[0, T]` equals `lswMeanRadius K r̄₀ t = (r̄₀³ + K t)^(1/3)`. -/
theorem lsw_mean_radius_eq {K r₀ T : ℝ} (rbar : ℝ → ℝ)
    (hcont : ContinuousOn rbar (Icc 0 T))
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ rbar t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => rbar s ^ 3) K t)
    (hinit : rbar 0 = r₀) :
    ∀ t ∈ Icc 0 T, rbar t = lswMeanRadius K r₀ t := by
  sorry

/-- **Existence.** Wherever `r̄₀³ + K t > 0`, the cube-law radius solves
`d(r̄³)/dt = K`. -/
theorem lswMeanRadius_hasDerivAt {K r₀ t : ℝ} (hpos : 0 < r₀ ^ 3 + K * t) :
    HasDerivAt (fun s => lswMeanRadius K r₀ s ^ 3) K t := by
  sorry

/-- **Growth exponent 1/3.** `r̄(t) / t^(1/3) → K^(1/3)` as `t → ∞`. -/
theorem lswMeanRadius_div_tendsto {K r₀ : ℝ} (hK : 0 < K) :
    Tendsto (fun t => lswMeanRadius K r₀ t / t ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (K ^ ((1 : ℝ) / 3))) := by
  sorry

end Coelestis.Microstructure

set_option autoImplicit false

/-!
# MK-10 · LSW coarsening: the cube-law rate 4A/9 from the selection condition

**Theory.** Lifshitz–Slyozov–Wagner (LSW) coarsening. In the mean-field
growth law `dr/dt = (A/r)(1/r* − 1/r)` (`lswGrowthRate`), write the particle
radius in units of the critical radius, `ρ = r/r*`, and suppose the critical
radius coarsens by the cube law `d(r*³)/dt = K` with an unknown constant
`K > 0`. In logarithmic time `τ = ln r*³` the reduced radius obeys
`dρ/dτ = v_γ(ρ) = γ (ρ − 1)/ρ² − ρ/3`, `γ = A/K` (`lswReducedVelocity`), and
`v_γ(ρ) = −p_γ(ρ)/(3ρ²)` with the cubic `p_γ(ρ) = ρ³ − 3γρ + 3γ`
(`lswSelectionCubic`). The LSW selection condition is that `v_γ` has a
positive double zero (the reduced flow is marginally stable at one size).

**Results.**
1. `lsw_reduced_radius_hasDerivAt`: for `r, r* > 0`, `K ≠ 0`, the growth law
   for `r` and `dr*/dt = K/(3 r*²)` give
   `d(r/r*)/dt = (K/r*³) v_{A/K}(r/r*)`.
2. `lsw_selection_double_root_iff`: for `ρ > 0`, `p_γ(ρ) = 0 ∧ p_γ'(ρ) = 0`
   iff `γ = 9/4` and `ρ = 3/2`.
3. `lsw_selected_rate`: the selection condition forces `K = 4A/9`.
4. `lsw_cube_law_selected`: if a mean radius obeys `d(r̄³)/dt = K` on
   `(0, T)` and the selection condition holds for `γ = A/K`, then
   `r̄(t)³ = r̄₀³ + (4A/9) t` (via MK-10.3 `lsw_cube_law`).

**Assumptions.** The growth law with `A > 0` is the MK-10 model input. Still
assumed, not derived: the cube-law form `d(r*³)/dt = K` (similarity ansatz),
the identification of the mean radius with the critical radius, and the
marginal-stability selection itself, which LSW justify from solute
conservation and the asymptotic stability of the size distribution.

**What this replaces.** MK-10.3 takes the rate `K` as an arbitrary constant;
here its LSW value is derived from the selection condition.

**Proof sketch.** Quotient rule and `field_simp`; the double-zero conditions
give `γ = ρ²` and `ρ²(3 − 2ρ) = 0`.

Catalogue: MK-10 (derived strengthening of MK-10.3).
Written by Claude Opus 5.5 medium; not yet built.
-/

namespace Coelestis.Microstructure

/-- LSW reduced velocity `dρ/dτ` of the reduced radius `ρ = r/r*` in logarithmic
time `τ = ln r*³`, with `γ = A/K`. -/
noncomputable def lswReducedVelocity (γ ρ : ℝ) : ℝ := γ * (ρ - 1) / ρ ^ 2 - ρ / 3

/-- LSW selection cubic `ρ³ − 3γρ + 3γ = −3ρ² · lswReducedVelocity γ ρ`. -/
noncomputable def lswSelectionCubic (γ ρ : ℝ) : ℝ := ρ ^ 3 - 3 * γ * ρ + 3 * γ

/-- The reduced velocity is `−p_γ(ρ)/(3ρ²)`. -/
theorem lswReducedVelocity_eq (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    lswReducedVelocity γ ρ = -lswSelectionCubic γ ρ / (3 * ρ ^ 2) := by
  sorry

/-- **Reduced LSW dynamics.** The growth law for `r` and the cube law
`dr*/dt = K/(3 r*²)` for the critical radius give
`d(r/r*)/dt = (K/r*³) · lswReducedVelocity (A/K) (r/r*)`. -/
theorem lsw_reduced_radius_hasDerivAt {A K t : ℝ} (r rStar : ℝ → ℝ)
    (hK : K ≠ 0) (hr : 0 < r t) (hrStar : 0 < rStar t)
    (hGrowth : HasDerivAt r (lswGrowthRate A (rStar t) (r t)) t)
    (hCritical : HasDerivAt rStar (K / (3 * rStar t ^ 2)) t) :
    HasDerivAt (fun s => r s / rStar s)
      (K / rStar t ^ 3 * lswReducedVelocity (A / K) (r t / rStar t)) t := by
  sorry

/-- Derivative of the selection cubic in `ρ`. -/
theorem lswSelectionCubic_hasDerivAt (γ ρ : ℝ) :
    HasDerivAt (lswSelectionCubic γ) (3 * ρ ^ 2 - 3 * γ) ρ := by
  sorry

/-- **LSW selection.** A positive radius ratio is a double zero of the
selection cubic exactly when `γ = 9/4` and `ρ = 3/2`. -/
theorem lsw_selection_double_root_iff {γ ρ : ℝ} (hρ : 0 < ρ) :
    (lswSelectionCubic γ ρ = 0 ∧ deriv (lswSelectionCubic γ) ρ = 0) ↔
      (γ = 9 / 4 ∧ ρ = 3 / 2) := by
  sorry

/-- **LSW rate.** The selection condition at `γ = A/K` forces `K = 4A/9`. -/
theorem lsw_selected_rate {A K : ℝ} (hK : 0 < K)
    (hSelect : ∃ ρ, 0 < ρ ∧ lswSelectionCubic (A / K) ρ = 0 ∧
      deriv (lswSelectionCubic (A / K)) ρ = 0) :
    K = 4 * A / 9 := by
  sorry

/-- **LSW cube law with the selected rate.** A mean radius with constant
`d(r̄³)/dt = K` on `(0, T)`, under the selection condition for `γ = A/K`,
satisfies `r̄(t)³ = r̄₀³ + (4A/9) t` on `[0, T]`. -/
theorem lsw_cube_law_selected {A K r₀ T : ℝ} (hK : 0 < K) (rbar : ℝ → ℝ)
    (hcont : ContinuousOn rbar (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => rbar s ^ 3) K t)
    (hinit : rbar 0 = r₀)
    (hSelect : ∃ ρ, 0 < ρ ∧ lswSelectionCubic (A / K) ρ = 0 ∧
      deriv (lswSelectionCubic (A / K)) ρ = 0) :
    ∀ t ∈ Set.Icc 0 T, rbar t ^ 3 = r₀ ^ 3 + 4 * A / 9 * t := by
  sorry

end Coelestis.Microstructure
