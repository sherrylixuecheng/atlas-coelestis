import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib

/-!
# MK-10 · Lifshitz–Slyozov–Wagner coarsening: growth law and cube law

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

**Proof sketch.** Growth law: `lswGrowthRate A r* r = A (r − r*) / (r² r*)`, so its sign is that of
`r − r*`. Fastest growth: `f(2r*) − f(r) = A (1/r − 1/(2r*))² ≥ 0`. Cube law: as in MK-07, the
function `r̄(t)³ − K t` has zero derivative on `(0, T)`, so by the mean value theorem it is constant
on `[0, T]`; the cube root of a nonnegative number is unique. Exponent: for `t > 0`,
`(r̄₀³ + K t)^(1/3) / t^(1/3) = (r̄₀³ / t + K)^(1/3)`, and `x ↦ x^(1/3)` is continuous.

**Not covered.** The derivation of the growth law from the Gibbs–Thomson relation and quasi-static
diffusion (PT-01, CE-06); the LSW continuity equation for the size distribution, the self-similar
LSW distribution, its asymptotic stability, and the derivation of the LSW value of `K` and `r̄ = r*`; the
conservation of solute volume; Wagner's interface-controlled variant (`r̄² ∝ t`); finite volume
fraction corrections; the behaviour of a single particle's trajectory under the growth law.

Proofs of the statements in `CoelestisStatements/Microstructure/LSWCoarsening.lean`, with the same
names; `lake comparator` checks that they match. Catalogue id MK-10.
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
  unfold lswGrowthRate
  field_simp

/-- **Growth above the critical radius.** `dr/dt > 0` iff `r > r*`. -/
theorem lswGrowthRate_pos_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar) (hr : 0 < r) :
    0 < lswGrowthRate A rStar r ↔ rStar < r := by
  rw [lswGrowthRate_eq hrStar.ne' hr.ne', div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left hA, sub_pos]

/-- **Shrinkage below the critical radius.** `dr/dt < 0` iff `r < r*`. -/
theorem lswGrowthRate_neg_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar) (hr : 0 < r) :
    lswGrowthRate A rStar r < 0 ↔ r < rStar := by
  rw [lswGrowthRate_eq hrStar.ne' hr.ne', div_neg_iff]
  have hden : 0 < r ^ 2 * rStar := by positivity
  constructor
  · rintro (⟨-, hneg⟩ | ⟨hneg, -⟩)
    · exact absurd hden (not_lt.mpr hneg.le)
    · by_contra hle
      rw [not_lt] at hle
      exact absurd hneg (not_lt.mpr (mul_nonneg hA.le (sub_nonneg.mpr hle)))
  · intro hlt
    exact Or.inr ⟨mul_neg_of_pos_of_neg hA (sub_neg.mpr hlt), hden⟩

/-- **Critical radius.** `dr/dt = 0` iff `r = r*`. -/
theorem lswGrowthRate_eq_zero_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar)
    (hr : 0 < r) : lswGrowthRate A rStar r = 0 ↔ r = rStar := by
  rw [lswGrowthRate_eq hrStar.ne' hr.ne', div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  have hden : r ^ 2 * rStar ≠ 0 := by positivity
  simp [hA.ne', hden]

/-- **Maximal growth rate.** The growth rate never exceeds its value `A / (4 r*²)` at
`r = 2 r*`. -/
theorem lswGrowthRate_le_max {A rStar r : ℝ} (hA : 0 ≤ A) (hrStar : rStar ≠ 0) (hr : r ≠ 0) :
    lswGrowthRate A rStar r ≤ lswGrowthRate A rStar (2 * rStar) ∧
      lswGrowthRate A rStar (2 * rStar) = A / (4 * rStar ^ 2) := by
  have hdiff : lswGrowthRate A rStar (2 * rStar) - lswGrowthRate A rStar r =
      A * (1 / r - 1 / (2 * rStar)) ^ 2 := by
    unfold lswGrowthRate
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have : 0 ≤ A * (1 / r - 1 / (2 * rStar)) ^ 2 := by positivity
    linarith
  · unfold lswGrowthRate
    field_simp
    ring

/-- **Uniqueness of the fastest-growing radius.** For `A > 0` the maximal growth rate
is reached only at `r = 2 r*`. -/
theorem lswGrowthRate_eq_max_iff {A rStar r : ℝ} (hA : 0 < A) (hrStar : 0 < rStar)
    (hr : 0 < r) :
    lswGrowthRate A rStar r = lswGrowthRate A rStar (2 * rStar) ↔ r = 2 * rStar := by
  have hdiff : lswGrowthRate A rStar (2 * rStar) - lswGrowthRate A rStar r =
      A * (1 / r - 1 / (2 * rStar)) ^ 2 := by
    unfold lswGrowthRate
    field_simp
    ring
  constructor
  · intro heq
    rw [heq, sub_self, eq_comm, mul_eq_zero, or_iff_right hA.ne', pow_eq_zero_iff two_ne_zero,
      sub_eq_zero, one_div, one_div, inv_inj] at hdiff
    exact hdiff
  · rintro rfl; rfl

/-- **Cube law.** If `d(r̄³)/dt = K` on `(0, T)`, `r̄` is continuous on `[0, T]` and
`r̄(0) = r̄₀`, then `r̄(t)³ = r̄₀³ + K t` on `[0, T]`. -/
theorem lsw_cube_law {K r₀ T : ℝ} (rbar : ℝ → ℝ)
    (hcont : ContinuousOn rbar (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => rbar s ^ 3) K t)
    (hinit : rbar 0 = r₀) :
    ∀ t ∈ Icc 0 T, rbar t ^ 3 = r₀ ^ 3 + K * t := by
  intro t ht
  rcases ht.1.lt_or_eq with h0 | h0
  · set g : ℝ → ℝ := fun s => rbar s ^ 3 - K * s
    have hcont' : ContinuousOn g (Icc 0 t) :=
      ((hcont.mono (Icc_subset_Icc le_rfl ht.2)).pow 3).sub (continuousOn_const.mul continuousOn_id)
    have hd : ∀ x ∈ Ioo 0 t, HasDerivAt g 0 x := by
      intro x hx
      have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
      have h1 := (hode x hxT).sub ((hasDerivAt_id x).const_mul K)
      convert h1 using 1
      · funext s; simp [g]
      · ring
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h0 hcont' hd
    rw [sub_zero, eq_comm, div_eq_zero_iff, or_iff_left h0.ne', sub_eq_zero] at hc
    simp only [g, hinit] at hc
    linarith
  · subst h0; rw [hinit]; ring

/-- The cube of the cube-law mean radius is `r̄₀³ + K t` wherever that is nonnegative. -/
theorem lswMeanRadius_cube {K r₀ t : ℝ} (hnonneg : 0 ≤ r₀ ^ 3 + K * t) :
    lswMeanRadius K r₀ t ^ 3 = r₀ ^ 3 + K * t := by
  unfold lswMeanRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- **Uniqueness of the cube-law radius.** A nonnegative solution of `d(r̄³)/dt = K`
on `[0, T]` equals `lswMeanRadius K r̄₀ t = (r̄₀³ + K t)^(1/3)`. -/
theorem lsw_mean_radius_eq {K r₀ T : ℝ} (rbar : ℝ → ℝ)
    (hcont : ContinuousOn rbar (Icc 0 T))
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ rbar t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => rbar s ^ 3) K t)
    (hinit : rbar 0 = r₀) :
    ∀ t ∈ Icc 0 T, rbar t = lswMeanRadius K r₀ t := by
  intro t ht
  have h := lsw_cube_law rbar hcont hode hinit t ht
  unfold lswMeanRadius
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (hnonneg t ht)]
  norm_num

/-- **Existence.** Wherever `r̄₀³ + K t > 0`, the cube-law radius solves
`d(r̄³)/dt = K`. -/
theorem lswMeanRadius_hasDerivAt {K r₀ t : ℝ} (hpos : 0 < r₀ ^ 3 + K * t) :
    HasDerivAt (fun s => lswMeanRadius K r₀ s ^ 3) K t := by
  have hlin : HasDerivAt (fun s => r₀ ^ 3 + K * s) K t := by
    simpa using ((hasDerivAt_id t).const_mul K).const_add (r₀ ^ 3)
  refine hlin.congr_of_eventuallyEq ?_
  have hopen : IsOpen {s : ℝ | 0 < r₀ ^ 3 + K * s} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  filter_upwards [hopen.mem_nhds hpos] with s hs
  exact lswMeanRadius_cube (le_of_lt hs)

/-- **Growth exponent 1/3.** `r̄(t) / t^(1/3) → K^(1/3)` as `t → ∞`. -/
theorem lswMeanRadius_div_tendsto {K r₀ : ℝ} (hK : 0 < K) :
    Tendsto (fun t => lswMeanRadius K r₀ t / t ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (K ^ ((1 : ℝ) / 3))) := by
  have hlim : Tendsto (fun t : ℝ => r₀ ^ 3 * t⁻¹ + K) atTop (𝓝 (r₀ ^ 3 * 0 + K)) :=
    (tendsto_inv_atTop_zero.const_mul _).add_const _
  rw [mul_zero, zero_add] at hlim
  refine (hlim.rpow_const (Or.inr (by norm_num))).congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-r₀ ^ 3 / K)] with t ht hlarge
  have hsum : 0 < r₀ ^ 3 + K * t := by
    have := (div_lt_iff₀ hK).mp hlarge
    linarith
  unfold lswMeanRadius
  rw [← Real.div_rpow hsum.le ht.le]
  congr 1
  field_simp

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
  unfold lswReducedVelocity lswSelectionCubic
  field_simp
  ring

/-- **Reduced LSW dynamics.** The growth law for `r` and the cube law
`dr*/dt = K/(3 r*²)` for the critical radius give
`d(r/r*)/dt = (K/r*³) · lswReducedVelocity (A/K) (r/r*)`. -/
theorem lsw_reduced_radius_hasDerivAt {A K t : ℝ} (r rStar : ℝ → ℝ)
    (hK : K ≠ 0) (hr : 0 < r t) (hrStar : 0 < rStar t)
    (hGrowth : HasDerivAt r (lswGrowthRate A (rStar t) (r t)) t)
    (hCritical : HasDerivAt rStar (K / (3 * rStar t ^ 2)) t) :
    HasDerivAt (fun s => r s / rStar s)
      (K / rStar t ^ 3 * lswReducedVelocity (A / K) (r t / rStar t)) t := by
  have h := hGrowth.fun_div hCritical hrStar.ne'
  convert h using 1
  have hr0 : r t ≠ 0 := hr.ne'
  have hs0 : rStar t ≠ 0 := hrStar.ne'
  simp only [lswGrowthRate, lswReducedVelocity]
  field_simp

/-- Derivative of the selection cubic in `ρ`. -/
theorem lswSelectionCubic_hasDerivAt (γ ρ : ℝ) :
    HasDerivAt (lswSelectionCubic γ) (3 * ρ ^ 2 - 3 * γ) ρ := by
  have h := ((hasDerivAt_pow 3 ρ).fun_sub ((hasDerivAt_id' ρ).const_mul (3 * γ))).add_const
    (3 * γ)
  exact h.congr_deriv (by norm_num)

/-- **LSW selection.** A positive radius ratio is a double zero of the
selection cubic exactly when `γ = 9/4` and `ρ = 3/2`. -/
theorem lsw_selection_double_root_iff {γ ρ : ℝ} (hρ : 0 < ρ) :
    (lswSelectionCubic γ ρ = 0 ∧ deriv (lswSelectionCubic γ) ρ = 0) ↔
      (γ = 9 / 4 ∧ ρ = 3 / 2) := by
  rw [(lswSelectionCubic_hasDerivAt γ ρ).deriv]
  unfold lswSelectionCubic
  constructor
  · rintro ⟨hp, hd⟩
    have hγ : γ = ρ ^ 2 := by linarith
    subst hγ
    have h2 : ρ ^ 2 * (3 - 2 * ρ) = 0 := by linear_combination hp
    have hρ2 : ρ ^ 2 ≠ 0 := by positivity
    have h3 : 3 - 2 * ρ = 0 := (mul_eq_zero.1 h2).resolve_left hρ2
    have hρv : ρ = 3 / 2 := by linarith
    refine ⟨?_, hρv⟩
    rw [hρv]
    norm_num
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

/-- **LSW rate.** The selection condition at `γ = A/K` forces `K = 4A/9`. -/
theorem lsw_selected_rate {A K : ℝ} (hK : 0 < K)
    (hSelect : ∃ ρ, 0 < ρ ∧ lswSelectionCubic (A / K) ρ = 0 ∧
      deriv (lswSelectionCubic (A / K)) ρ = 0) :
    K = 4 * A / 9 := by
  obtain ⟨ρ, hρ, hp, hd⟩ := hSelect
  have hγ := ((lsw_selection_double_root_iff hρ).1 ⟨hp, hd⟩).1
  have hK0 : K ≠ 0 := hK.ne'
  field_simp at hγ
  linarith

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
  intro t ht
  rw [← lsw_selected_rate hK hSelect]
  exact lsw_cube_law rbar hcont hode hinit t ht

end Coelestis.Microstructure
