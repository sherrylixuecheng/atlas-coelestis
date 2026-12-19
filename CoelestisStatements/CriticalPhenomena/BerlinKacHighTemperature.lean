import CoelestisStatements.CriticalPhenomena.BerlinKacHardSphere
import CoelestisStatements.CriticalPhenomena.BerlinKacFourierCells

/-!
# CP-19 · Berlin–Kac spherical model: thermodynamic limit in the high-temperature phase

**Theory.** On the periodic hypercube `(ℤ / (L+1))^d` with `N = (L+1)^d` sites, the
nearest-neighbour spherical model with the hard constraint `∑ sᵢ² = N` has, after Fourier
diagonalisation and dropping the constant `d`-dependent ground-state energy, the couplings
`λ_k = -β g_L(k)`, where `g_L(k) = ∑ⱼ (1 - cos (2π kⱼ / (L+1)))` is `berlinKacTorusGap` and
`β > 0` is the inverse temperature in units of the dispersion prefactor (the convention of
CP-44). The continuum symbol on the unit cube is `g(x) = ∑ⱼ (1 - cos (2π xⱼ))`
(`bkCubeGap`). We prove the Berlin–Kac formula for the free energy in the uncondensed
(high-temperature) phase:

`lim_{L → ∞} (log Z_hard,L + (N/2) log N) / N = (β m* - ∫ log (m* + g)) / 2 + log (2π/β) / 2`,

whenever `m* > 0` solves the infinite-volume spherical equation `∫ (m* + g)⁻¹ = β`.
Here `Z_hard,L = berlinKacHardPartition λ` is the CP-55 integral over the unit sphere with
Mathlib's surface measure `volume.toSphere`; the term `(N/2) log N` accounts for the radius
`√N` (see CP-55).

**Version proved.** Uncondensed phase only, stated through the explicit hypothesis that the
limiting spherical equation has a positive root `m*`. For `d ≥ 3` this is the phase
`β < β_c = ∫ g⁻¹`; for `d ≤ 2` it holds for every `β > 0`; neither of these
characterisations is proved here. We prove unconditionally that a root exists whenever
`β ≤ ∫ (u₀ + g)⁻¹` for some `u₀ > 0` (`berlinKac_cube_mass_exists`), in particular for
`0 < β ≤ 1/(1 + 2d)` (`berlinKac_torus_freeEnergy_highTemp`), giving an unconditional
thermodynamic limit at high temperature in every dimension `d ≥ 1`.

**Results.**
* `berlinKac_cells_action_ge`: for every `u > 0` the normalized finite saddle action
  `A_N(u)/N` is at least `F(m*) - β ε`, `F(u) = β u - ∫ log (u + g)`, with `ε` the mesh error
  between the lattice and continuum symbols (one logarithmic tangent at `m* + g`);
* `berlinKac_cells_action_le`: `A_N(m*)/N ≤ F(m*) + ε / m*`;
* `berlinKac_cells_saddle_action_near`: at the finite saddle `m_N`,
  `|A_N(m_N)/N - F(m*)| ≤ β ε + ε / m*` (CP-44 minimality);
* `berlinKac_cells_mass_ge`: the finite saddle mass satisfies `m* - ε ≤ m_N`, so the gap
  stays bounded below uniformly in `N` (this is what fails in the condensed phase);
* `berlinKac_gaussianAction_scaled`: the CP-54 Gaussian action at `z = β m`, `λ = -β g`
  equals `A(m)/2 + (N/2) log (2π/β)`;
* `berlinKac_hard_scaled_near`: CP-55's explicit estimate rewritten in the CP-44 variables;
* `berlinKac_torus_freeEnergy_near`: the per-site error at a fixed side `L + 1 ≥ 2`, explicit
  in `ε_L = 2π d/(L+1)` and the CP-55 shell width `δ`;
* `berlinKac_torus_freeEnergy_limit`: the thermodynamic limit above, with `δ = (L+1)^(-1/3)`;
* `berlinKac_cube_mass_exists`, `berlinKac_torus_freeEnergy_highTemp`: existence of `m*`.

**Proof sketch.** The CP-44 saddle `m_L` minimises the finite action; comparing with
the limiting functional by the tangent inequality `log a - log b ≤ (a - b)/b` on equal-weight
Fourier cells (`BKCells`, `bk_uniform_cells`) and the mesh error `ε_L = 2π d/(L+1)`
(`bk_cube_mesh_error`) gives `A_L(m_L)/N → F(m*)`. The same comparison applied to the
resolvent shows `m_L ≥ m* - ε_L`, hence the CP-55 gap `z - λ_k ≥ β m* / 2` eventually, so
CP-55's explicit estimate with `δ_L = (L+1)^(-1/3)` (`δ_L² N ≥ (L+1)^(1/3) → ∞`) has
per-site error `O(δ_L + log N / N) → 0`.

**Assumptions.** `d ≥ 1`; `β > 0`; a positive root `m*` of `∫ (m* + g)⁻¹ = β` (explicit
hypothesis). Diagonal couplings indexed by Fourier labels, as in CP-55.

**Not covered.** The condensed phase (`d ≥ 3`, `β > β_c`), where the gap closes like `1/N`
and CP-55 degenerates; the identification `β_c = ∫ g⁻¹ < ∞ ⟺ d ≥ 3` (compare
`BerlinKacInfrared`, which uses the zone `[-π, π]^d` and the symbol `2 ∑ (1 - cos kᵢ)`);
the matrix (real-space) form of the hard-sphere integral; analyticity and the critical
exponents.

Statement file: proofs are `sorry`; proved in
`Coelestis.CriticalPhenomena.BerlinKacHighTemperature`.

Catalogue: CP-19 (thermodynamic limit, high-temperature phase).
-/

open MeasureTheory Filter Set Real
open scoped Topology BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

section Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Limiting (Brillouin-zone) saddle functional `F(u) = β u - ∫ log (u + g)`. -/
noncomputable def berlinKacLimitAction (μ : Measure Ω) (g : Ω → ℝ) (β u : ℝ) : ℝ :=
  β * u - ∫ x, Real.log (u + g x) ∂μ

/-- Equal-weight cells carry total mass one: the integral of a constant is the constant. -/
lemma bkCells_integral_const {ι : Type*} [Fintype ι] [Nonempty ι] {cell : Ω → ι}
    (cells : BKCells μ cell) (c : ℝ) : ∫ _x, c ∂μ = c :=
  sorry

/-- The normalized finite saddle action as a cell average. -/
lemma bkCells_action_eq {ι : Type*} [Fintype ι] [Nonempty ι] {cell : Ω → ι}
    (cells : BKCells μ cell) (gap : ι → ℝ) (β u : ℝ) :
    berlinKacSaddleAction gap β u / (Fintype.card ι : ℝ) =
      β * u - ∫ x, Real.log (u + gap (cell x)) ∂μ :=
  sorry

/-- **Lower bound for every mass.** If `m* > 0` solves the limiting equation
`∫ (m* + g)⁻¹ = β`, then for every `u > 0` the normalized finite action is at least
`F(m*) - β ε`. -/
theorem berlinKac_cells_action_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : Ω → ℝ) (gap : ι → ℝ) (cell : Ω → ι) (β ms u ε : ℝ)
    (cells : BKCells μ cell) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hms : 0 < ms) (hu : 0 < u) (hgap : ∀ i, 0 ≤ gap i)
    (hl : Integrable (fun x => Real.log (ms + g x)) μ)
    (hi : Integrable (fun x => (ms + g x)⁻¹) μ)
    (hβ : ∫ x, (ms + g x)⁻¹ ∂μ = β)
    (hmesh : ∀ᵐ x ∂μ, |gap (cell x) - g x| ≤ ε) :
    berlinKacLimitAction μ g β ms - β * ε ≤
      berlinKacSaddleAction gap β u / (Fintype.card ι : ℝ) :=
  sorry

/-- **Upper bound at the limiting mass.** `A_N(m*)/N ≤ F(m*) + ε / m*`. -/
theorem berlinKac_cells_action_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : Ω → ℝ) (gap : ι → ℝ) (cell : Ω → ι) (β ms ε : ℝ)
    (cells : BKCells μ cell) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hms : 0 < ms) (hε : 0 ≤ ε) (hgap : ∀ i, 0 ≤ gap i)
    (hl : Integrable (fun x => Real.log (ms + g x)) μ)
    (hmesh : ∀ᵐ x ∂μ, |gap (cell x) - g x| ≤ ε) :
    berlinKacSaddleAction gap β ms / (Fintype.card ι : ℝ) ≤
      berlinKacLimitAction μ g β ms + ε / ms :=
  sorry

/-- **Finite saddle action converges to the limiting functional**, quantitatively. -/
theorem berlinKac_cells_saddle_action_near {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : Ω → ℝ) (gap : ι → ℝ) (cell : Ω → ι) (β ms m ε : ℝ)
    (cells : BKCells μ cell) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hms : 0 < ms) (hm : 0 < m) (hε : 0 ≤ ε) (hgap : ∀ i, 0 ≤ gap i)
    (hl : Integrable (fun x => Real.log (ms + g x)) μ)
    (hi : Integrable (fun x => (ms + g x)⁻¹) μ)
    (hβ : ∫ x, (ms + g x)⁻¹ ∂μ = β)
    (hs : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hmesh : ∀ᵐ x ∂μ, |gap (cell x) - g x| ≤ ε) :
    |berlinKacSaddleAction gap β m / (Fintype.card ι : ℝ) - berlinKacLimitAction μ g β ms| ≤
      β * ε + ε / ms :=
  sorry

/-- **Uniform lower bound on the finite saddle mass** in the uncondensed phase:
`m* - ε ≤ m_N` when the limiting symbol satisfies `0 ≤ g ≤ G`. -/
theorem berlinKac_cells_mass_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : Ω → ℝ) (gap : ι → ℝ) (cell : Ω → ι) (β ms m ε G : ℝ)
    (cells : BKCells μ cell) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hG0 : 0 ≤ G) (hgG : ∀ᵐ x ∂μ, g x ≤ G)
    (hms : 0 < ms) (hm : 0 < m) (hε : 0 ≤ ε) (hgap : ∀ i, 0 ≤ gap i)
    (hi : Integrable (fun x => (ms + g x)⁻¹) μ)
    (hβ : ∫ x, (ms + g x)⁻¹ ∂μ = β)
    (hs : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hmesh : ∀ᵐ x ∂μ, |gap (cell x) - g x| ≤ ε) :
    ms - ε ≤ m :=
  sorry

end Cells

section Hard

variable {ι : Type*} [Fintype ι]

/-- The CP-54 Gaussian action at `z = β m` with couplings `λ = -β g` is half the CP-44
saddle action plus `(N/2) log (2π/β)`. -/
theorem berlinKac_gaussianAction_scaled (gap : ι → ℝ) (β m : ℝ) (hβ : 0 < β)
    (hpos : ∀ i, 0 < m + gap i) :
    berlinKacGaussianAction (fun i => -(β * gap i)) (β * m) =
      berlinKacSaddleAction gap β m / 2 + (Fintype.card ι : ℝ) / 2 * Real.log (2 * π / β) :=
  sorry

/-- **CP-55 in the CP-44 variables.** For the hard-sphere integral with couplings
`λ = -β gap`, `0 ≤ gap ≤ G`, at the finite saddle `∑ (m + gap)⁻¹ = N β`, the log partition
integral plus `(N/2) log N` is `A(m)/2 + (N/2) log (2π/β)` up to the CP-55 error. -/
theorem berlinKac_hard_scaled_near [Nonempty ι] (gap : ι → ℝ) (β m G δ : ℝ)
    (hβ : 0 < β) (hm : 0 < m) (hgap : ∀ i, 0 ≤ gap i) (hgapG : ∀ i, gap i ≤ G)
    (hs : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card ι)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * (β * m) * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (berlinKacHardPartition (fun i => -(β * gap i))) +
          (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) -
          (berlinKacSaddleAction gap β m / 2 +
            (Fintype.card ι : ℝ) / 2 * Real.log (2 * π / β))| ≤
      (β * m + β * G + 1) * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 +
        Real.log ((Fintype.card ι : ℝ) / (2 * δ)) :=
  sorry

end Hard

section Torus

lemma bkCubeGap_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ bkCubeGap x :=
  sorry

lemma bkCubeGap_le {d : ℕ} (x : Fin d → ℝ) : bkCubeGap x ≤ 2 * d :=
  sorry

lemma berlinKacTorusGap_nonneg (d L : ℕ) (k : Fin d → Fin (L + 1)) :
    0 ≤ berlinKacTorusGap d L k :=
  sorry

lemma berlinKacTorusGap_le (d L : ℕ) (k : Fin d → Fin (L + 1)) :
    berlinKacTorusGap d L k ≤ 2 * d :=
  sorry

lemma continuous_bkCubeGap (d : ℕ) : Continuous (bkCubeGap (d := d)) :=
  sorry

lemma bk_integrableOn_cube {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (bkCube d) :=
  sorry

lemma bk_cube_integrable_log (d : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (u + bkCubeGap x)) (bkCube d) :=
  sorry

lemma bk_cube_integrable_inv (d : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : Fin d → ℝ => (u + bkCubeGap x)⁻¹) (bkCube d) :=
  sorry

lemma bk_card_torus (d L : ℕ) : Fintype.card (Fin d → Fin (L + 1)) = (L + 1) ^ d :=
  sorry

/-- **Fixed-size bound.** At side `L + 1 ≥ 2` with the CP-44 torus saddle `m`, the per-site
hard-sphere free energy differs from the Berlin–Kac value by an explicit error. -/
theorem berlinKac_torus_freeEnergy_near (d L : ℕ) (β ms m δ : ℝ)
    (hβ : 0 < β) (hms : 0 < ms) (hm : 0 < m) (hmβ : m ≤ β⁻¹)
    (huncond : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β)
    (hs : berlinKacResolvent (berlinKacTorusGap d L) m =
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)))
    (hlarge : 4 * Real.exp (-(δ ^ 2 * (β * m) *
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16)) ≤ 1) :
    |(Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
        (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
          Real.log (2 * π / β) / 2)| ≤
      (β * ((d : ℝ) * (2 * π / (L + 1 : ℝ))) + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / ms) / 2 +
        ((2 + 2 * d * β) * (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * δ / 2 + Real.log 2 +
          Real.log ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) / (2 * δ))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) :=
  sorry

/-- **Thermodynamic limit of the Berlin–Kac free energy in the uncondensed phase.**
If `m* > 0` solves `∫_{[0,1)^d} (m* + g)⁻¹ = β`, the per-site hard-sphere free energy on the
periodic hypercube of side `L + 1` converges to `F(m*)/2 + log (2π/β)/2`. -/
theorem berlinKac_torus_freeEnergy_limit (d : ℕ) (hd : 1 ≤ d) (β ms : ℝ) (hβ : 0 < β)
    (hms : 0 < ms) (huncond : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
          Real.log (2 * π / β) / 2)) :=
  sorry

/-- The unit cube has total mass one. -/
lemma bk_cube_integral_const (d : ℕ) (c : ℝ) : ∫ _x in bkCube d, c = c :=
  sorry

/-- **Existence of the limiting mass.** If `β ≤ ∫ (u₀ + g)⁻¹` for some `u₀ > 0`, the limiting
spherical equation `∫ (m* + g)⁻¹ = β` has a root `m* ≥ u₀` (intermediate value theorem for the
continuous decreasing resolvent `u ↦ ∫ (u + g)⁻¹`). -/
theorem berlinKac_cube_mass_exists (d : ℕ) (β u₀ : ℝ) (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hle : β ≤ ∫ x in bkCube d, (u₀ + bkCubeGap x)⁻¹) :
    ∃ ms : ℝ, u₀ ≤ ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β :=
  sorry

/-- **Unconditional high-temperature thermodynamic limit.** For `d ≥ 1` and
`0 < β ≤ 1/(1 + 2d)` the limiting spherical equation has a root `m* ≥ 1`, and the per-site
hard-sphere free energy on the periodic hypercube converges to `F(m*)/2 + log (2π/β)/2`. -/
theorem berlinKac_torus_freeEnergy_highTemp (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β)
    (hβle : β ≤ (1 + 2 * d : ℝ)⁻¹) :
    ∃ ms : ℝ, 1 ≤ ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β ∧
      Tendsto (fun L : ℕ =>
          (Real.log (berlinKacHardPartition
              (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
              Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
            (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
        (𝓝 (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
            Real.log (2 * π / β) / 2)) :=
  sorry

end Torus

end Coelestis.CriticalPhenomena
