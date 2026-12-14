import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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
