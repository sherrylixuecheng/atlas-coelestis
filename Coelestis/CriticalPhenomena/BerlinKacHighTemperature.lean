import Coelestis.CriticalPhenomena.BerlinKacHardSphere
import Coelestis.CriticalPhenomena.BerlinKacFourierCells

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
    (cells : BKCells μ cell) (c : ℝ) : ∫ _x, c ∂μ = c := by
  have h := cells.average (fun _ => c)
  have hv : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h, mul_div_cancel_left₀ _ hv]

/-- The normalized finite saddle action as a cell average. -/
lemma bkCells_action_eq {ι : Type*} [Fintype ι] [Nonempty ι] {cell : Ω → ι}
    (cells : BKCells μ cell) (gap : ι → ℝ) (β u : ℝ) :
    berlinKacSaddleAction gap β u / (Fintype.card ι : ℝ) =
      β * u - ∫ x, Real.log (u + gap (cell x)) ∂μ := by
  have hv : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  unfold berlinKacSaddleAction
  rw [sub_div, mul_assoc, mul_div_cancel_left₀ _ hv,
    cells.average (fun i => Real.log (u + gap i))]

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
      berlinKacSaddleAction gap β u / (Fintype.card ι : ℝ) := by
  have ht := berlinKac_integrated_tangent (μ := μ) (fun x => u + gap (cell x))
    (fun x => ms + g x) (u - ms + ε)
    (Eventually.of_forall fun x => add_pos_of_pos_of_nonneg hu (hgap _))
    (by filter_upwards [hg] with x hx; exact add_pos_of_pos_of_nonneg hms hx)
    (by filter_upwards [hmesh] with x hx; linarith [(abs_le.mp hx).2])
    (cells.integrable (fun i => Real.log (u + gap i))) hl hi
  rw [hβ] at ht
  rw [bkCells_action_eq cells]
  unfold berlinKacLimitAction
  nlinarith [ht]

/-- **Upper bound at the limiting mass.** `A_N(m*)/N ≤ F(m*) + ε / m*`. -/
theorem berlinKac_cells_action_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : Ω → ℝ) (gap : ι → ℝ) (cell : Ω → ι) (β ms ε : ℝ)
    (cells : BKCells μ cell) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hms : 0 < ms) (hε : 0 ≤ ε) (hgap : ∀ i, 0 ≤ gap i)
    (hl : Integrable (fun x => Real.log (ms + g x)) μ)
    (hmesh : ∀ᵐ x ∂μ, |gap (cell x) - g x| ≤ ε) :
    berlinKacSaddleAction gap β ms / (Fintype.card ι : ℝ) ≤
      berlinKacLimitAction μ g β ms + ε / ms := by
  have ht := berlinKac_integrated_tangent (μ := μ) (fun x => ms + g x)
    (fun x => ms + gap (cell x)) ε
    (by filter_upwards [hg] with x hx; exact add_pos_of_pos_of_nonneg hms hx)
    (Eventually.of_forall fun x => add_pos_of_pos_of_nonneg hms (hgap _))
    (by filter_upwards [hmesh] with x hx; linarith [(abs_le.mp hx).1]) hl
    (cells.integrable (fun i => Real.log (ms + gap i)))
    (cells.integrable (fun i => (ms + gap i)⁻¹))
  have hinv : ∫ x, (ms + gap (cell x))⁻¹ ∂μ ≤ ms⁻¹ := by
    rw [cells.average (fun i => (ms + gap i)⁻¹)]
    have hv : (0 : ℝ) < Fintype.card ι := by positivity
    rw [div_le_iff₀ hv]
    calc ∑ i, (ms + gap i)⁻¹ ≤ ∑ _i : ι, ms⁻¹ :=
          Finset.sum_le_sum fun i _ => inv_anti₀ hms (by linarith [hgap i])
      _ = ms⁻¹ * Fintype.card ι := by simp [mul_comm]
  have h2 : ε * ∫ x, (ms + gap (cell x))⁻¹ ∂μ ≤ ε / ms := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hε
  rw [bkCells_action_eq cells]
  unfold berlinKacLimitAction
  linarith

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
      β * ε + ε / ms := by
  have hlo := berlinKac_cells_action_ge g gap cell β ms m ε cells hg hms hm hgap hl hi hβ hmesh
  have hup := berlinKac_cells_action_le g gap cell β ms ε cells hg hms hε hgap hl hmesh
  have hmin : berlinKacSaddleAction gap β m ≤ berlinKacSaddleAction gap β ms := by
    rcases eq_or_ne ms m with h | h
    · rw [h]
    · exact (berlinKac_saddleAction_lt gap β m ms hgap hm hms h hs).le
  have hv : (0 : ℝ) < Fintype.card ι := by positivity
  have hmin' := div_le_div_of_nonneg_right hmin hv.le
  have hβ0 : 0 ≤ β := by
    rw [← hβ]
    exact integral_nonneg_of_ae (by
      filter_upwards [hg] with x hx; exact inv_nonneg.mpr (by linarith))
  have : 0 ≤ ε / ms := div_nonneg hε hms.le
  rw [abs_le]; constructor <;> nlinarith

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
    ms - ε ≤ m := by
  by_contra hcon
  push Not at hcon
  set a := m + ε with ha
  have hapos : 0 < a := by positivity
  have has : 0 < ms - a := by linarith
  have hv : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hpt : ∀ᵐ x ∂μ, (ms + g x)⁻¹ + (ms - a) / (ms + G) ^ 2 ≤ (m + gap (cell x))⁻¹ := by
    filter_upwards [hg, hgG, hmesh] with x h0 hGx hx
    have h1 : 0 < a + g x := by linarith
    have h2 : 0 < ms + g x := by linarith
    have h3 : (a + g x)⁻¹ ≤ (m + gap (cell x))⁻¹ :=
      inv_anti₀ (add_pos_of_pos_of_nonneg hm (hgap _)) (by linarith [(abs_le.mp hx).2])
    have h4 : (a + g x)⁻¹ - (ms + g x)⁻¹ = (ms - a) / ((a + g x) * (ms + g x)) := by
      field_simp; ring
    have h5 : (a + g x) * (ms + g x) ≤ (ms + G) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) h2.le (by linarith)
    have h6 : (ms - a) / (ms + G) ^ 2 ≤ (ms - a) / ((a + g x) * (ms + g x)) :=
      div_le_div_of_nonneg_left has.le (mul_pos h1 h2) h5
    linarith
  have hint := integral_mono_ae (hi.add (cells.integrable fun _ => (ms - a) / (ms + G) ^ 2))
    (cells.integrable fun i => (m + gap i)⁻¹) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add hi (cells.integrable fun _ => (ms - a) / (ms + G) ^ 2), hβ,
    bkCells_integral_const cells, cells.average (fun i => (m + gap i)⁻¹)] at hint
  have hres : (∑ i, (m + gap i)⁻¹) / (Fintype.card ι : ℝ) = β := by
    unfold berlinKacResolvent at hs; rw [hs, mul_div_cancel_left₀ _ hv]
  rw [hres] at hint
  have hpos : 0 < (ms - a) / (ms + G) ^ 2 := div_pos has (by positivity)
  linarith

end Cells

section Hard

variable {ι : Type*} [Fintype ι]

/-- The CP-54 Gaussian action at `z = β m` with couplings `λ = -β g` is half the CP-44
saddle action plus `(N/2) log (2π/β)`. -/
theorem berlinKac_gaussianAction_scaled (gap : ι → ℝ) (β m : ℝ) (hβ : 0 < β)
    (hpos : ∀ i, 0 < m + gap i) :
    berlinKacGaussianAction (fun i => -(β * gap i)) (β * m) =
      berlinKacSaddleAction gap β m / 2 + (Fintype.card ι : ℝ) / 2 * Real.log (2 * π / β) := by
  have h : ∀ i, Real.log (2 * π / (β * m - -(β * gap i))) / 2 =
      Real.log (2 * π / β) / 2 - Real.log (m + gap i) / 2 := by
    intro i
    rw [show β * m - -(β * gap i) = β * (m + gap i) by ring, ← div_div,
      Real.log_div (by positivity) (hpos i).ne']
    ring
  unfold berlinKacGaussianAction berlinKacSaddleAction
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_div, nsmul_eq_mul, Finset.card_univ]
  ring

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
        Real.log ((Fintype.card ι : ℝ) / (2 * δ)) := by
  have hpos : ∀ i, 0 < m + gap i := fun i => add_pos_of_pos_of_nonneg hm (hgap i)
  have hsad : ∑ i, (β * m - -(β * gap i))⁻¹ = (Fintype.card ι : ℝ) := by
    have : ∀ i, (β * m - -(β * gap i))⁻¹ = β⁻¹ * (m + gap i)⁻¹ := by
      intro i; rw [show β * m - -(β * gap i) = β * (m + gap i) by ring, mul_inv]
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum]
    unfold berlinKacResolvent at hs
    rw [hs]; field_simp
  have h := berlinKacHard_log_near_action_explicit (fun i => -(β * gap i)) (β * G) δ (β * m)
    (β * m) (fun i => by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hβ.le (hgap i))]
      exact mul_le_mul_of_nonneg_left (hgapG i) hβ.le)
    (mul_pos hβ hm) (fun i => by nlinarith [hgap i]) hsad hδ0 hδ1 hN2 hlarge
  rw [berlinKac_gaussianAction_scaled gap β m hβ hpos,
    abs_of_pos (mul_pos hβ hm)] at h
  exact h

end Hard

section Torus

lemma bkCubeGap_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ bkCubeGap x :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)

lemma bkCubeGap_le {d : ℕ} (x : Fin d → ℝ) : bkCubeGap x ≤ 2 * d := by
  unfold bkCubeGap
  calc ∑ j, (1 - Real.cos (2 * π * x j)) ≤ ∑ _j : Fin d, (2 : ℝ) :=
        Finset.sum_le_sum fun j _ => by linarith [Real.neg_one_le_cos (2 * π * x j)]
    _ = 2 * d := by simp [mul_comm]

lemma berlinKacTorusGap_nonneg (d L : ℕ) (k : Fin d → Fin (L + 1)) :
    0 ≤ berlinKacTorusGap d L k :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)

lemma berlinKacTorusGap_le (d L : ℕ) (k : Fin d → Fin (L + 1)) :
    berlinKacTorusGap d L k ≤ 2 * d := by
  unfold berlinKacTorusGap
  calc ∑ j, (1 - Real.cos (2 * π * (k j).val / (L + 1 : ℝ))) ≤ ∑ _j : Fin d, (2 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          linarith [Real.neg_one_le_cos (2 * π * (k j).val / (L + 1 : ℝ))]
    _ = 2 * d := by simp [mul_comm]

lemma continuous_bkCubeGap (d : ℕ) : Continuous (bkCubeGap (d := d)) := by
  unfold bkCubeGap; fun_prop

lemma bk_integrableOn_cube {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (bkCube d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ => Ico_subset_Icc_self)

lemma bk_cube_integrable_log (d : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (u + bkCubeGap x)) (bkCube d) :=
  bk_integrableOn_cube (((continuous_const.add (continuous_bkCubeGap d))).log fun x =>
    (add_pos_of_pos_of_nonneg hu (bkCubeGap_nonneg x)).ne')

lemma bk_cube_integrable_inv (d : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : Fin d → ℝ => (u + bkCubeGap x)⁻¹) (bkCube d) :=
  bk_integrableOn_cube (((continuous_const.add (continuous_bkCubeGap d))).inv₀ fun x =>
    (add_pos_of_pos_of_nonneg hu (bkCubeGap_nonneg x)).ne')

lemma bk_card_torus (d L : ℕ) : Fintype.card (Fin d → Fin (L + 1)) = (L + 1) ^ d := by
  simp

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
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
  set N : ℝ := (Fintype.card (Fin d → Fin (L + 1)) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast (show 0 < 2 by norm_num).trans_le hN2
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  set ε : ℝ := (d : ℝ) * (2 * π / (L + 1 : ℝ)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hA := berlinKac_cells_saddle_action_near (μ := volume.restrict (bkCube d)) bkCubeGap
    (berlinKacTorusGap d L) (bkCell L) β ms m ε (bk_uniform_cells d L)
    (Eventually.of_forall bkCubeGap_nonneg) hms hm hε0 (berlinKacTorusGap_nonneg d L)
    (bk_cube_integrable_log d hms) (bk_cube_integrable_inv d hms) huncond hs
    (bk_cube_mesh_error d L)
  have hH := berlinKac_hard_scaled_near (berlinKacTorusGap d L) β m (2 * d) δ hβ hm
    (berlinKacTorusGap_nonneg d L) (berlinKacTorusGap_le d L) hs hδ0 hδ1 hN2 hlarge
  rw [← hN] at hH
  have hβm : β * m ≤ 1 := by
    calc β * m ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left hmβ hβ.le
      _ = 1 := mul_inv_cancel₀ hβ.ne'
  have hH' : |Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          N / 2 * Real.log N -
          (berlinKacSaddleAction (berlinKacTorusGap d L) β m / 2 +
            N / 2 * Real.log (2 * π / β))| ≤
      (2 + 2 * d * β) * N * δ / 2 + Real.log 2 + Real.log (N / (2 * δ)) := by
    refine hH.trans ?_
    have : (β * m + β * (2 * d) + 1) * N * δ ≤ (2 + 2 * d * β) * N * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ0.le
      apply mul_le_mul_of_nonneg_right _ hNpos.le
      nlinarith
    linarith
  have hsplit : (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          N / 2 * Real.log N) / N -
        (berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms / 2 +
          Real.log (2 * π / β) / 2) =
      (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          N / 2 * Real.log N -
          (berlinKacSaddleAction (berlinKacTorusGap d L) β m / 2 +
            N / 2 * Real.log (2 * π / β))) / N +
        (berlinKacSaddleAction (berlinKacTorusGap d L) β m / N -
          berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms) / 2 := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hNpos, abs_div, abs_two]
  have h1 := div_le_div_of_nonneg_right hH' hNpos.le
  have h2 := div_le_div_of_nonneg_right hA (zero_le_two : (0 : ℝ) ≤ 2)
  linarith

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
          Real.log (2 * π / β) / 2)) := by
  choose m hm using fun L => (berlinKac_torus_saddle_existsUnique d L β hβ).exists
  have hNval : ∀ L : ℕ, (Fintype.card (Fin d → Fin (L + 1)) : ℝ) = ((L : ℝ) + 1) ^ d := by
    intro L; rw [bk_card_torus]; push_cast; ring
  have hLinf : Tendsto (fun L : ℕ => (L : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hNge : ∀ L : ℕ, (L : ℝ) + 1 ≤ (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
    intro L; rw [hNval]
    exact le_self_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) (by omega)
  have hNinf : Tendsto (fun L : ℕ => (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop atTop :=
    tendsto_atTop_mono hNge hLinf
  have hε : Tendsto (fun L : ℕ => (d : ℝ) * (2 * π / (L + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (2 * Real.pi)).const_mul (d : ℝ)
  have hδ : Tendsto (fun L : ℕ => ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hLinf
  have hcube : Tendsto (fun L : ℕ => ((L : ℝ) + 1) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hLinf
  have hlogN : Tendsto (fun L : ℕ => Real.log (Fintype.card (Fin d → Fin (L + 1)) : ℝ) /
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hNinf
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using this
  have hb : Tendsto (fun L : ℕ =>
      (β * ((d : ℝ) * (2 * π / (L + 1 : ℝ))) + (d : ℝ) * (2 * π / (L + 1 : ℝ)) / ms) / 2 +
        (1 + d * β) * ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ)) +
        4 / 3 * (Real.log (Fintype.card (Fin d → Fin (L + 1)) : ℝ) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ))) atTop (𝓝 0) := by
    have := ((((hε.const_mul β).add (hε.div_const ms)).div_const 2).add
      (hδ.const_mul (1 + d * β))).add (hlogN.const_mul (4 / 3))
    simpa using this
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  have hev1 : ∀ᶠ L : ℕ in atTop, (d : ℝ) * (2 * π / (L + 1 : ℝ)) < ms / 2 :=
    (tendsto_order.1 hε).2 _ (half_pos hms)
  have hev2 : ∀ᶠ L : ℕ in atTop,
      16 * Real.log 4 / (β * (ms / 2)) ≤ ((L : ℝ) + 1) ^ (1 / 3 : ℝ) :=
    hcube.eventually_ge_atTop _
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with L h1 h2 h3
  rw [Real.dist_eq]
  have hmL : ms / 2 ≤ m L := by
    have := berlinKac_cells_mass_ge (μ := volume.restrict (bkCube d)) bkCubeGap
      (berlinKacTorusGap d L) (bkCell L) β ms (m L) ((d : ℝ) * (2 * π / (L + 1 : ℝ))) (2 * d)
      (bk_uniform_cells d L) (Eventually.of_forall bkCubeGap_nonneg) (by positivity)
      (Eventually.of_forall bkCubeGap_le) hms (hm L).1 (by positivity)
      (berlinKacTorusGap_nonneg d L) (bk_cube_integrable_inv d hms) huncond (hm L).2.1
      (bk_cube_mesh_error d L)
    linarith
  have hL1 : (1 : ℝ) < (L : ℝ) + 1 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast h3
    linarith
  have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hδ0 : 0 < ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hδ1 : ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL1 (by norm_num)
  have hN2 : 2 ≤ Fintype.card (Fin d → Fin (L + 1)) := by
    rw [bk_card_torus]
    calc 2 ≤ L + 1 := by omega
      _ ≤ (L + 1) ^ d := Nat.le_self_pow (by omega) _
  have hNpos : (0 : ℝ) < (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := hL0.trans_le (hNge L)
  have hδsq : (((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ 2 * ((L : ℝ) + 1) =
      ((L : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add_one hL0.ne']
    norm_num
  have hlarge : 4 * Real.exp (-((((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ 2 * (β * m L) *
      (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16)) ≤ 1 := by
    have hpos : 0 < β * (ms / 2) := by positivity
    have hc := h2
    rw [div_le_iff₀ hpos] at hc
    have e1 := mul_le_mul_of_nonneg_left (hNge L)
      (sq_nonneg (((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))))
    have e2 : β * (ms / 2) ≤ β * m L := mul_le_mul_of_nonneg_left hmL hβ.le
    have e3 := mul_le_mul (hδsq ▸ e1) e2 hpos.le (by positivity)
    have hk : Real.log 4 ≤ (((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ 2 * (β * m L) *
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 16 := by nlinarith
    calc _ ≤ 4 * Real.exp (-Real.log 4) := by gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hnear := berlinKac_torus_freeEnergy_near d L β ms (m L) _ hβ hms (hm L).1 (hm L).2.2.2
    huncond (hm L).2.1 hδ0 hδ1 hN2 hlarge
  refine hnear.trans ?_
  have hlogδ : Real.log (((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))) = -(1 / 3) * Real.log ((L : ℝ) + 1) :=
    Real.log_rpow hL0 _
  have hlog : Real.log 2 + Real.log ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) /
      (2 * ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ)))) ≤
      4 / 3 * Real.log (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
    rw [Real.log_div hNpos.ne' (by positivity), Real.log_mul (by norm_num) hδ0.ne', hlogδ]
    have := Real.log_le_log hL0 (hNge L)
    linarith
  have hsplit : ((2 + 2 * d * β) * (Fintype.card (Fin d → Fin (L + 1)) : ℝ) *
        ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ)) / 2 + Real.log 2 +
        Real.log ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) /
          (2 * ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) =
      (1 + d * β) * ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ)) +
        (Real.log 2 + Real.log ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) /
          (2 * ((L : ℝ) + 1) ^ (-(1 / 3 : ℝ))))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) := by
    field_simp; ring
  rw [hsplit]
  have := div_le_div_of_nonneg_right hlog hNpos.le
  rw [mul_div_assoc] at this
  linarith

/-- The unit cube has total mass one. -/
lemma bk_cube_integral_const (d : ℕ) (c : ℝ) : ∫ _x in bkCube d, c = c := by
  have : Nonempty (Fin d → Fin (0 + 1)) := ⟨fun _ => 0⟩
  exact bkCells_integral_const (bk_uniform_cells d 0) c

/-- **Existence of the limiting mass.** If `β ≤ ∫ (u₀ + g)⁻¹` for some `u₀ > 0`, the limiting
spherical equation `∫ (m* + g)⁻¹ = β` has a root `m* ≥ u₀` (intermediate value theorem for the
continuous decreasing resolvent `u ↦ ∫ (u + g)⁻¹`). -/
theorem berlinKac_cube_mass_exists (d : ℕ) (β u₀ : ℝ) (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hle : β ≤ ∫ x in bkCube d, (u₀ + bkCubeGap x)⁻¹) :
    ∃ ms : ℝ, u₀ ≤ ms ∧ ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β := by
  have hcont : ContinuousOn (fun u : ℝ => ∫ x in bkCube d, (u + bkCubeGap x)⁻¹)
      (Icc u₀ (u₀ + β⁻¹)) := by
    apply continuousOn_of_dominated (bound := fun _ => u₀⁻¹)
    · intro u hu
      exact (bk_cube_integrable_inv d (hu₀.trans_le hu.1)).aestronglyMeasurable
    · intro u hu
      refine Eventually.of_forall fun x => ?_
      have hp : 0 < u + bkCubeGap x := by linarith [bkCubeGap_nonneg x, hu.1]
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact inv_anti₀ hu₀ (by linarith [bkCubeGap_nonneg x, hu.1])
    · exact bk_integrableOn_cube continuous_const
    · refine Eventually.of_forall fun x => ?_
      exact (continuousOn_id.add continuousOn_const).inv₀ fun u hu =>
        (show 0 < u + bkCubeGap x by
          linarith [bkCubeGap_nonneg x, hu.1]).ne'
  have hb : 0 < u₀ + β⁻¹ := by positivity
  have hhi : ∫ x in bkCube d, (u₀ + β⁻¹ + bkCubeGap x)⁻¹ ≤ β := by
    calc ∫ x in bkCube d, (u₀ + β⁻¹ + bkCubeGap x)⁻¹ ≤ ∫ _x in bkCube d, (u₀ + β⁻¹)⁻¹ :=
          integral_mono (bk_cube_integrable_inv d hb) (bk_integrableOn_cube continuous_const)
            fun x => inv_anti₀ hb (by linarith [bkCubeGap_nonneg x])
      _ = (u₀ + β⁻¹)⁻¹ := bk_cube_integral_const d _
      _ ≤ (β⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hβ) (by linarith)
      _ = β := inv_inv β
  obtain ⟨ms, hmem, hms⟩ := intermediate_value_Icc' (by linarith [inv_pos.mpr hβ]) hcont
    ⟨hhi, hle⟩
  exact ⟨ms, hmem.1, hms⟩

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
            Real.log (2 * π / β) / 2)) := by
  have hlow : (1 + 2 * d : ℝ)⁻¹ ≤ ∫ x in bkCube d, (1 + bkCubeGap x)⁻¹ := by
    calc (1 + 2 * d : ℝ)⁻¹ = ∫ _x in bkCube d, (1 + 2 * d : ℝ)⁻¹ :=
          (bk_cube_integral_const d _).symm
      _ ≤ ∫ x in bkCube d, (1 + bkCubeGap x)⁻¹ :=
          integral_mono (bk_integrableOn_cube continuous_const)
            (bk_cube_integrable_inv d one_pos)
            fun x => inv_anti₀ (by linarith [bkCubeGap_nonneg x])
              (by linarith [bkCubeGap_le x])
  obtain ⟨ms, hms1, hms⟩ := berlinKac_cube_mass_exists d β 1 hβ one_pos (hβle.trans hlow)
  exact ⟨ms, hms1, hms,
    berlinKac_torus_freeEnergy_limit d hd β ms hβ (one_pos.trans_le hms1) hms⟩

end Torus

end Coelestis.CriticalPhenomena
