import Coelestis.CriticalPhenomena.BerlinKacCriticalBeta

/-!
# CP-19 · Berlin–Kac spherical model: the exact free energy in every dimension, and a phase transition iff `d > 2`

**Theory.** The Berlin–Kac spherical model on the periodic hypercube `(ℤ/(L+1))^d`, in the
conventions of `BerlinKacHighTemperature` (CP-58) and `BerlinKacCriticalBeta` (CP-59): continuum
symbol `g(x) = ∑ⱼ (1 - cos (2π xⱼ))` on the unit cube `[0,1)^d`, limiting action
`F_β(u) = β u - ∫ log (u + g)`, variational free energy `ψ_d(β) = inf_{u ≥ 0} F_β(u)`
(`berlinKacVariationalFreeEnergy`) and critical inverse temperature `β_c = ∫ g⁻¹`.
This module removes the restriction `d ≥ 3` from the exact free-energy formula and assembles
the two halves of "phase transition iff `d > 2`" into single equivalences.

We prove, for every dimension `d ≥ 1`:

* `berlinKac_cube_gap_pos_ae_of_one_le`, `berlinKac_cube_integrable_log_gap_of_one_le`:
  `g > 0` almost everywhere and `log g` is integrable on the cube (CP-59.18/CP-59.21 had
  `d ≥ 3`, through `∫ g⁻¹ < ∞`; here the bound `g(x) ≥ 1 - cos (2π x₀)` reduces it to the
  one-dimensional integrability of `log (1 - cos (2π t))`, which holds because `1 - cos (2π t)`
  is analytic and not identically zero);
* `berlinKac_variationalFreeEnergy_eq_root_of_one_le`: if `m* > 0` solves `∫ (m* + g)⁻¹ = β`,
  the infimum `ψ_d(β)` is attained at `m*` (CP-59.23 without `d ≥ 3`);
* `berlinKac_torus_freeEnergy_limit_formula`: **the exact Berlin–Kac free energy.** For every
  `β > 0` the per-site hard-sphere log-partition function on the torus converges to
  `ψ_d(β)/2 + log (2π/β)/2`;
* `berlinKac_torus_nn_freeEnergy_limit_formula`: the same for the real-space nearest-neighbour
  coupling `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}`: limit `β d + ψ_d(2β)/2 + log (2π/(2β))/2`;
* `berlinKac_variationalFreeEnergy_analyticAt_lowDim`: `ψ_d` is real-analytic on `(0, ∞)` for
  `d = 1, 2`;
* `berlinKac_physicalFreeEnergy_analytic_iff`, `berlinKac_freeEnergy_analytic_iff`,
  `berlinKac_nn_physicalFreeEnergy_analytic_iff`: **phase transition iff `d > 2`.** The
  thermodynamic free energy (any function that is the limit at every `β > 0`; for the
  Fourier-diagonal model, the explicit formula; for the real-space model, any limit function)
  is real-analytic at every `β > 0` if and only if `d ≤ 2`.

**Assumptions.** `d ≥ 1`, `β > 0`; the limits are taken along the tori `(ℤ/(L+1))^d`,
`L → ∞`, with the hard constraint on the unit sphere and Mathlib's surface measure
(normalization `(N/2) log N`, CP-55). Lean's `Real.log 0 = 0` is used only on the null set
`{g = 0}`.

**Proof sketch.** On the cube minus the null hyperplane `{x₀ = 0}` (`Measure.ae_eval_ne` for
the product measure), `0 < 1 - cos (2π x₀) ≤ g(x) ≤ 2d`, so `|log g| ≤ 2d + |log (1 - cos (2π x₀))|`,
and the right side is integrable by `MeromorphicOn.intervalIntegrable_log` and
`integrable_comp_eval`. The root minimizes `F_β` by the integrated tangent inequality of CP-56
exactly as in CP-59.23. For `d ≤ 2` the formula follows from CP-59.8 and the root identity; for
`d ≥ 3` it is CP-59.38. The equivalences combine CP-59.42 (`d ≤ 2`, analytic) with CP-59.39
(`d ≥ 3`, not analytic at `β_c`) and uniqueness of limits; the real-space version uses the
identity `Z_NN(β) = exp (N β d) Z(2β)` of CP-59.40.

**Not covered.** Exhaustions of `ℤ^d` other than the periodic tori (free or fixed boundary
boxes); the order of the transition, critical exponents and the spontaneous magnetisation.

Catalogue: CP-19 (exact free energy on `ℤ^d`, phase transition iff `d > 2`).
-/

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

section LogGap

variable (d : ℕ)

/-- The restricted volume on the cube is the product of the restricted volumes on `[0, 1)`. -/
private lemma bk_cube_measure_eq_pi :
    volume.restrict (bkCube d) = Measure.pi (fun _ : Fin d => volume.restrict (Ico (0 : ℝ) 1)) := by
  rw [bkCube, volume_pi, Measure.restrict_pi_pi]

/-- `1 - cos (2π t) > 0` for `0 < t < 1`. -/
private lemma bk_one_sub_cos_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < 1 - Real.cos (2 * π * t) := by
  have hne : Real.cos (2 * π * t) ≠ 1 := by
    intro h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (x := 2 * π * t) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).1 h
    have : t = 0 := by
      rcases mul_eq_zero.1 this with h2 | h2
      · exact absurd h2 (by positivity)
      · exact h2
    linarith
  exact sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hne)

/-- One term of the symbol is at most the symbol. -/
private lemma bk_term_le_gap (x : Fin d → ℝ) (j : Fin d) :
    1 - Real.cos (2 * π * x j) ≤ bkCubeGap x :=
  Finset.single_le_sum (f := fun j => 1 - Real.cos (2 * π * x j))
    (fun _ _ => sub_nonneg.2 (Real.cos_le_one _)) (Finset.mem_univ j)

/-- Almost every point of the cube has first coordinate in `(0, 1)`. -/
private lemma bk_cube_ae_coord (hd : 1 ≤ d) :
    ∀ᵐ x ∂volume.restrict (bkCube d), 0 < x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ < 1 := by
  have h1 : ∀ᵐ x ∂volume.restrict (bkCube d), x ⟨0, hd⟩ ≠ 0 := by
    rw [bk_cube_measure_eq_pi]
    exact Measure.ae_eval_ne _ _ _
  filter_upwards [h1, ae_restrict_mem (bk_cube_measurable d)] with x hx hmem
  have hm := hmem ⟨0, hd⟩ (mem_univ _)
  exact ⟨lt_of_le_of_ne hm.1 (Ne.symm hx), hm.2⟩

/-- `log (1 - cos (2π t))` is integrable on `[0, 1)`. -/
private lemma bk_log_one_sub_cos_integrableOn :
    IntegrableOn (fun t : ℝ => Real.log (1 - Real.cos (2 * π * t))) (Ico 0 1) := by
  have h : IntervalIntegrable (fun t : ℝ => Real.log (1 - Real.cos (2 * π * t))) volume 0 1 := by
    apply MeromorphicOn.intervalIntegrable_log
    intro t _
    have hc : AnalyticAt ℝ (fun s : ℝ => Real.cos (2 * π * s)) t :=
      Real.analyticAt_cos.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    exact (analyticAt_const.sub hc).meromorphicAt
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).1 h

/-- For `d ≥ 1` the symbol is positive almost everywhere on the cube. -/
theorem berlinKac_cube_gap_pos_ae_of_one_le (hd : 1 ≤ d) :
    ∀ᵐ x ∂volume.restrict (bkCube d), 0 < bkCubeGap x := by
  filter_upwards [bk_cube_ae_coord d hd] with x hx
  exact (bk_one_sub_cos_pos hx.1 hx.2).trans_le (bk_term_le_gap d x _)

/-- **`log g` is integrable on the cube in every dimension `d ≥ 1`.** -/
theorem berlinKac_cube_integrable_log_gap_of_one_le (hd : 1 ≤ d) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (bkCubeGap x)) (bkCube d) := by
  have hφ : IntegrableOn
      (fun x : Fin d → ℝ => Real.log (1 - Real.cos (2 * π * x ⟨0, hd⟩))) (bkCube d) := by
    have h := integrable_comp_eval (μ := fun _ : Fin d => volume.restrict (Ico (0 : ℝ) 1))
      (i := (⟨0, hd⟩ : Fin d)) bk_log_one_sub_cos_integrableOn
    unfold IntegrableOn
    rw [bk_cube_measure_eq_pi]
    exact h
  refine Integrable.mono' (hφ.norm.add (bk_integrableOn_cube (continuous_const (y := (2 * d : ℝ)))))
    (measurable_bkCubeGap d).log.aestronglyMeasurable ?_
  filter_upwards [bk_cube_ae_coord d hd] with x hx
  have hc := bk_one_sub_cos_pos hx.1 hx.2
  have hle := bk_term_le_gap d x ⟨0, hd⟩
  have hg : 0 < bkCubeGap x := hc.trans_le hle
  have hup : Real.log (bkCubeGap x) ≤ bkCubeGap x - 1 := Real.log_le_sub_one_of_pos hg
  have hlow : Real.log (1 - Real.cos (2 * π * x ⟨0, hd⟩)) ≤ Real.log (bkCubeGap x) :=
    Real.log_le_log hc hle
  have habs := neg_abs_le (Real.log (1 - Real.cos (2 * π * x ⟨0, hd⟩)))
  have hgle := bkCubeGap_le x
  have hn : 0 ≤ |Real.log (1 - Real.cos (2 * π * x ⟨0, hd⟩))| := abs_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  constructor <;> linarith

private lemma bk_integrable_log_shift_of_one_le (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (u + bkCubeGap x)) (bkCube d) := by
  rcases hu.eq_or_lt with rfl | hu
  · simpa only [zero_add] using berlinKac_cube_integrable_log_gap_of_one_le d hd
  · exact bk_cube_integrable_log d hu

end LogGap

section RootMin

variable (d : ℕ)

/-- Abbreviation for the limiting action on the unit cube. -/
local notation "𝔉" => berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap

private lemma bk_psi_eq_of_min' {β u₀ : ℝ} (hu₀ : 0 ≤ u₀)
    (hmin : ∀ u, 0 ≤ u → 𝔉 β u₀ ≤ 𝔉 β u) :
    berlinKacVariationalFreeEnergy d β = 𝔉 β u₀ := by
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
  have hbdd : BddBelow (Set.range fun u : Set.Ici (0 : ℝ) => 𝔉 β u) := by
    refine ⟨𝔉 β u₀, ?_⟩
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact hmin u hu
  unfold berlinKacVariationalFreeEnergy
  apply le_antisymm
  · exact ciInf_le hbdd ⟨u₀, hu₀⟩
  · exact le_ciInf fun u => hmin u.1 u.2

private lemma bk_root_min_of_one_le (hd : 1 ≤ d) {β ms : ℝ} (hms : 0 < ms)
    (hI : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) (u : ℝ) (hu : 0 ≤ u) :
    𝔉 β ms ≤ 𝔉 β u := by
  have hpos := berlinKac_cube_gap_pos_ae_of_one_le d hd
  have ht := berlinKac_integrated_tangent (μ := volume.restrict (bkCube d))
    (fun x => u + bkCubeGap x) (fun x => ms + bkCubeGap x) (u - ms)
    (by filter_upwards [hpos] with x hx; linarith)
    (Eventually.of_forall fun x => by linarith [bkCubeGap_nonneg x])
    (Eventually.of_forall fun x => by simp)
    (bk_integrable_log_shift_of_one_le d hd hu) (bk_cube_integrable_log d hms)
    (bk_cube_integrable_inv d hms)
  rw [hI] at ht
  simp only [berlinKacLimitAction] at ht ⊢
  nlinarith [ht]

/-- **The infimum is attained at the spherical root, in every dimension `d ≥ 1`.** If `m* > 0`
solves `∫ (m* + g)⁻¹ = β`, then `ψ_d(β) = F_β(m*)`. -/
theorem berlinKac_variationalFreeEnergy_eq_root_of_one_le (hd : 1 ≤ d) {β ms : ℝ}
    (hms : 0 < ms) (hI : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) :
    berlinKacVariationalFreeEnergy d β =
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms :=
  bk_psi_eq_of_min' d hms.le (bk_root_min_of_one_le d hd hms hI)

end RootMin

section Formula

variable (d : ℕ)

/-- **CP-19, the exact Berlin–Kac free energy in every dimension.** For `d ≥ 1` and every
`β > 0`, the per-site hard-sphere log-partition function on the periodic hypercube converges to
`ψ_d(β)/2 + log (2π/β)/2`, with `ψ_d(β) = inf_{u ≥ 0} (β u - ∫_{[0,1)^d} log (u + g))`. -/
theorem berlinKac_torus_freeEnergy_limit_formula (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  rcases le_or_gt d 2 with hd2 | hd3
  · obtain ⟨ms, hms, hI, hT⟩ := berlinKac_torus_freeEnergy_limit_lowDim d hd hd2 β hβ
    rwa [berlinKac_variationalFreeEnergy_eq_root_of_one_le d hd hms hI]
  · exact berlinKac_torus_freeEnergy_limit_all d hd3 β hβ

private lemma bk_hard_pos' {ι' : Type*} [Fintype ι'] [Nonempty ι'] (lam : ι' → ℝ) :
    0 < berlinKacHardPartition lam := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι'›
  have : Nontrivial (EuclideanSpace ℝ ι') := by
    refine nontrivial_of_ne (EuclideanSpace.single i (1 : ℝ)) 0 fun h => ?_
    have := congrArg (fun v : EuclideanSpace ℝ ι' => v i) h
    simp at this
  have : NeZero ((volume : Measure (EuclideanSpace ℝ ι')).toSphere) :=
    ⟨Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ ι')))⟩
  unfold berlinKacHardPartition
  refine integral_exp_pos ?_
  exact (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_berlinKacQuad lam).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **CP-19, real-space nearest-neighbour free energy in every dimension.** For `d ≥ 1` and
`β > 0`, the per-site log-partition function of the real-space model with coupling
`β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` on the torus converges to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`. -/
theorem berlinKac_torus_nn_freeEnergy_limit_formula (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacTorusNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (β * d + (berlinKacVariationalFreeEnergy d (2 * β) / 2 +
        Real.log (2 * π / (2 * β)) / 2))) := by
  have h := (berlinKac_torus_freeEnergy_limit_formula d hd (2 * β) (by positivity)).const_add
    (β * d)
  refine h.congr' (Eventually.of_forall fun L => ?_)
  have hN : (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only
  rw [berlinKac_torus_nn_partition_eq, Real.log_mul (Real.exp_pos _).ne' (bk_hard_pos' _).ne',
    Real.log_exp]
  field_simp
  ring

end Formula

section Analytic

variable (d : ℕ)

private lemma bk_log_two_pi_div_analyticAt {β : ℝ} (hβ : 0 < β) :
    AnalyticAt ℝ (fun b : ℝ => Real.log (2 * π / b)) β :=
  (analyticAt_const.div analyticAt_id hβ.ne').log (div_pos (by positivity) hβ)

/-- **CP-19, `ψ_d` is real-analytic for `d = 1, 2`.** -/
theorem berlinKac_variationalFreeEnergy_analyticAt_lowDim (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {β : ℝ}
    (hβ : 0 < β) : AnalyticAt ℝ (berlinKacVariationalFreeEnergy d) β := by
  have hF := (berlinKac_freeEnergy_analyticAt_lowDim d hd1 hd2
    (fun b => berlinKacVariationalFreeEnergy d b / 2 + Real.log (2 * π / b) / 2)
    (fun b hb => berlinKac_torus_freeEnergy_limit_formula d hd1 b hb) hβ).1
  have h := (hF.sub ((bk_log_two_pi_div_analyticAt hβ).div analyticAt_const two_ne_zero)).mul
    (analyticAt_const (v := (2 : ℝ)))
  refine h.congr (Eventually.of_forall fun b => ?_)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  ring

/-- **CP-19, phase transition iff `d > 2` (physical free energy).** Let `d ≥ 1` and let `F β`
be the thermodynamic limit of the per-site hard-sphere log-partition function on the torus for
every `β > 0`. Then `F` is real-analytic at every `β > 0` if and only if `d ≤ 2`; for `d ≥ 3` it
fails at `β_c`. -/
theorem berlinKac_physicalFreeEnergy_analytic_iff (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ F β) ↔ d ≤ 2 := by
  constructor
  · intro hA
    by_contra hd3
    have hd3' : 3 ≤ d := by omega
    have hβc := berlinKacCriticalBeta_toReal_pos d hd3'
    exact berlinKac_physicalFreeEnergy_not_analyticAt d hd3' F hF
      ⟨fun b => -F b / b, (hA _ hβc).neg.div analyticAt_id hβc.ne', EventuallyEq.rfl⟩
  · intro hd2 β hβ
    exact (berlinKac_freeEnergy_analyticAt_lowDim d hd hd2 F hF hβ).1

/-- **CP-19, phase transition iff `d > 2` (explicit formula).** For `d ≥ 1` the Berlin–Kac
free energy `β ↦ ψ_d(β)/2 + log (2π/β)/2` (the thermodynamic limit at every `β > 0`) is
real-analytic at every `β > 0` if and only if `d ≤ 2`. -/
theorem berlinKac_freeEnergy_analytic_iff (hd : 1 ≤ d) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ
      (fun b => berlinKacVariationalFreeEnergy d b / 2 + Real.log (2 * π / b) / 2) β) ↔
      d ≤ 2 :=
  berlinKac_physicalFreeEnergy_analytic_iff d hd _
    (fun β hβ => berlinKac_torus_freeEnergy_limit_formula d hd β hβ)

/-- **CP-19, phase transition iff `d > 2` (real-space nearest-neighbour model).** Let `d ≥ 1`
and let `F β` be the thermodynamic limit of the per-site log-partition function of the
real-space model `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` on the torus for every `β > 0`. Then `F` is
real-analytic at every `β > 0` if and only if `d ≤ 2`. -/
theorem berlinKac_nn_physicalFreeEnergy_analytic_iff (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacTorusNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ F β) ↔ d ≤ 2 := by
  set f : ℝ → ℝ := fun b => berlinKacVariationalFreeEnergy d b / 2 + Real.log (2 * π / b) / 2
    with hf
  have hFeq : ∀ b : ℝ, 0 < b → F b = b * d + f (2 * b) := fun b hb =>
    tendsto_nhds_unique (hF b hb) (berlinKac_torus_nn_freeEnergy_limit_formula d hd b hb)
  rw [← berlinKac_freeEnergy_analytic_iff d hd]
  constructor
  · intro hA β hβ
    have hβ2 : 0 < β / 2 := half_pos hβ
    have h1 : AnalyticAt ℝ (fun b : ℝ => F (b / 2)) β :=
      (hA _ hβ2).comp_of_eq (analyticAt_id.div analyticAt_const two_ne_zero) rfl
    have h2 := h1.sub ((analyticAt_id.div analyticAt_const two_ne_zero).mul
      (analyticAt_const (v := (d : ℝ))))
    refine h2.congr ?_
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id_eq]
    rw [hFeq _ (half_pos hb)]
    simp only [hf]
    rw [show 2 * (b / 2) = b by ring]
    ring
  · intro hA β hβ
    have h1 : AnalyticAt ℝ (fun b : ℝ => f (2 * b)) β :=
      (hA _ (by positivity)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    have h2 := (analyticAt_id.mul (analyticAt_const (v := (d : ℝ)))).add h1
    refine h2.congr ?_
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    rw [hFeq _ hb]

end Analytic

end Coelestis.CriticalPhenomena
