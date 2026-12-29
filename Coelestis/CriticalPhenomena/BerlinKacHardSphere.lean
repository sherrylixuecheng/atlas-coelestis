import Coelestis.CriticalPhenomena.BerlinKacShellLaplace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# CP-19 · Berlin–Kac hard spherical constraint: Laplace estimate in finite volume

**Theory.** The Berlin–Kac spherical model integrates the Boltzmann weight
`exp ((1/2) ∑ i, λᵢ sᵢ²)` (couplings already diagonalised, inverse temperature absorbed)
over the *hard* constraint `∑ i, sᵢ² = N`, `N = card ι`, with the rotation-invariant surface
measure. Writing `s = √N ω` with `ω` on the unit sphere, this is
`Z_hard = ∫_{‖ω‖ = 1} exp ((N/2) ∑ i, λᵢ ωᵢ²) dσ(ω)`,
where `σ = volume.toSphere` is Mathlib's surface measure on the unit sphere of
`EuclideanSpace ℝ ι` (`σ(univ) = N · vol(unit ball)`). The physical surface measure on the
sphere of radius `√N` is `N^((N-1)/2) σ`, an `N`-dependent constant that is independent
of the couplings.

**Version proved.** Finite `N`, no thermodynamic limit, nondegenerate (uncondensed)
saddle. We identify `Z_hard` with the Gaussian saddle action
`Φ(z) = z N / 2 + ∑ i, log (2π / (z - λᵢ)) / 2` of CP-54 (`berlinKacGaussianAction`):

* `berlinKac_polar_shell`: generalized polar coordinates for an annulus
  `a ≤ ‖x‖ ≤ b` (`0 < a ≤ b`) in any finite-dimensional real normed space with a Haar
  measure: `∫_{annulus} h (x / ‖x‖) dμ = (∫ h dμ.toSphere) · ∫_a^b r^(n-1) dr`;
* `berlinKacShellPartition_eq_euclidean`: the soft-shell integral of CP-54 on `ι → ℝ`
  equals the same integral over the annulus `√(N(1-δ)) ≤ ‖x‖ ≤ √(N(1+δ))` in
  `EuclideanSpace ℝ ι`;
* `berlinKacShell_hard_bounds`: if `|λᵢ| ≤ Λ` and `0 < δ < 1`, then
  `e^{-ΛNδ/2} Z_hard ρ ≤ Z_δ ≤ e^{ΛNδ/2} Z_hard ρ`, where `Z_δ` is the CP-54 shell integral and
  `ρ = ∫_{√(N(1-δ))}^{√(N(1+δ))} r^(N-1) dr` (closed form in `berlinKacRadialFactor_eq`);
* `berlinKacHard_log_near_action`: under the CP-54 saddle hypotheses
  (`∑ (z - λᵢ)⁻¹ = N`, `m ≤ z - λᵢ`, `m > 0`, `4 exp(-δ² m N / 16) ≤ 1`) and `0 < δ < 1`,
  `|log Z_hard + log ρ - Φ(z)| ≤ (|z| + Λ) N δ / 2 + log 2`;
* `berlinKacHard_log_near_action_explicit`: for `N ≥ 2` the radial factor is removed,
  `|log Z_hard + (N/2) log N - Φ(z)| ≤ (|z| + Λ + 1) N δ / 2 + log 2 + log (N / (2δ))`.
  Dividing by `N`, the per-site hard-constraint free energy equals `(Φ(z) - (N/2) log N)/N`
  up to `(|z| + Λ + 1) δ / 2 + (log 2 + log (N/(2δ)))/N`, which is `o(1)` for, e.g.,
  `δ = N^(-1/3)` when `z`, `Λ` stay bounded and `m` stays bounded below.

**Proof sketch.** In polar coordinates `x = r ω`, the weight is `exp (r² Q(ω)/2)` with
`Q(ω) = ∑ λᵢ ωᵢ²`, `|Q(ω)| ≤ Λ`. On the shell `|r² - N| ≤ N δ`, so the weight lies within
`e^{±ΛNδ/2}` of `exp (N Q(ω)/2)`, which depends on the direction only; the polar
formula (Mathlib's `measurePreserving_homeomorphUnitSphereProd`) factorizes its integral as
`Z_hard · ρ`. Combine with the two-sided CP-54 estimate of `log Z_δ`. For the explicit
radial factor, `ρ = (b^N - a^N)/N` with `b² - a² = 2Nδ`, so
`2δ N^(N/2)/N ≤ ρ ≤ (N(1+δ))^(N/2)/N`.

**Assumptions.** `ι` finite and nonempty; diagonal couplings `λ` (the eigenvalues of the
real symmetric coupling matrix, cf. `berlinKacShell_matrix_eq`) bounded by `Λ`; a positive
gap `m` between the saddle multiplier and the spectrum, with `δ² m N` large.

**Not covered.** (The matrix form of `Z_hard`, by rotation invariance of `toSphere`, is the
appended `berlinKacHard_matrix_eq`.) The condensed regime where the gap `m` closes like `1/N` (the low-temperature phase for
`d > 2`), where this estimate degenerates; the thermodynamic limit on `ℤ^d` and the `d > 2`
transition criterion itself (see `BerlinKacInfrared`, `BerlinKacCondensedAction`).

Catalogue: CP-19 (hard-constraint identification step).
-/

open MeasureTheory Metric Set Real

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Radial integral of the indicator of `[a, b]` against `r^k dr` on `(0, ∞)`. -/
theorem berlinKac_radial_integral (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r : Ioi (0 : ℝ), (Icc a b).indicator (fun _ => (1 : ℝ)) r.val
        ∂(Measure.volumeIoiPow k) = ∫ r in a..b, r ^ k := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => (ENNReal.ofReal (r ^ k)).toReal • (Icc a b).indicator (fun _ => (1 : ℝ)) r)]
  have hsub : Icc a b ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le ha hr.1
  have hpt : ∀ r : ℝ,
      (ENNReal.ofReal (r ^ k)).toReal • (Icc a b).indicator (fun _ => (1 : ℝ)) r =
        (Icc a b).indicator (fun r => r ^ k) r := by
    intro r
    by_cases hr : r ∈ Icc a b
    · simp only [indicator_of_mem hr, smul_eq_mul, mul_one]
      exact ENNReal.toReal_ofReal (pow_nonneg (ha.le.trans hr.1) _)
    · simp [indicator_of_notMem hr]
  simp_rw [hpt]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Generalized polar coordinates on an annulus `a ≤ ‖x‖ ≤ b` with `0 < a`: a function of the
direction `x / ‖x‖` integrates to its sphere integral times `∫_a^b r^(n-1) dr`. -/
theorem berlinKac_polar_shell (μ : Measure E) [μ.IsAddHaarMeasure] (h : E → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, h (‖x‖⁻¹ • x) ∂μ =
      (∫ ω : sphere (0 : E) 1, h ω ∂μ.toSphere) *
        ∫ r in a..b, r ^ (Module.finrank ℝ E - 1) := by
  set S : Set E := {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hS0 : S ⊆ ({0}ᶜ : Set E) := by
    intro x hx hx0
    simp only [mem_singleton_iff] at hx0
    have := hx.1; rw [hx0, norm_zero] at this; linarith
  have h0m : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  rw [← inter_eq_right.mpr hS0, ← setIntegral_indicator hSm,
    ← integral_subtype_comap h0m]
  rw [← berlinKac_radial_integral _ ha hab, ← integral_prod_mul]
  rw [← (Measure.measurePreserving_homeomorphUnitSphereProd μ).integral_comp'
    (f := (homeomorphUnitSphereProd E).toMeasurableEquiv)]
  congr 1
  ext y
  simp only [Homeomorph.toMeasurableEquiv_coe, homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_snd_coe]
  by_cases hyS : (y : E) ∈ S
  · rw [indicator_of_mem hyS, indicator_of_mem (show ‖(y : E)‖ ∈ Icc a b from hyS), mul_one]
  · rw [indicator_of_notMem hyS, indicator_of_notMem (show ‖(y : E)‖ ∉ Icc a b from hyS),
      mul_zero]

end Polar

section Hard

variable {ι : Type*} [Fintype ι]

/-- Diagonal quadratic form `∑ i, λᵢ xᵢ²` on `EuclideanSpace ℝ ι`. -/
noncomputable def berlinKacQuad (lam : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, lam i * x i ^ 2

/-- Hard spherical-constraint partition integral, written on the unit sphere:
`∫_{‖ω‖=1} exp ((N/2) ∑ λᵢ ωᵢ²) dσ(ω)` with `σ = volume.toSphere`. With `s = √N ω` this is
the integral of `exp ((1/2) ∑ λᵢ sᵢ²)` over `∑ sᵢ² = N`, up to the coupling-independent
factor `N^((N-1)/2)` relating the two surface measures. -/
noncomputable def berlinKacHardPartition (lam : ι → ℝ) : ℝ :=
  ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1,
    Real.exp ((Fintype.card ι : ℝ) / 2 * berlinKacQuad lam ω)
    ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere

/-- Radial factor `∫_{√(N(1-δ))}^{√(N(1+δ))} r^(N-1) dr` of the soft shell. -/
noncomputable def berlinKacRadialFactor (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ :=
  ∫ r in √((Fintype.card ι : ℝ) * (1 - δ))..√((Fintype.card ι : ℝ) * (1 + δ)),
    r ^ (Fintype.card ι - 1)

/-- The soft shell as an annulus in `EuclideanSpace ℝ ι`. -/
def berlinKacEuclidShell (ι : Type*) [Fintype ι] (δ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | √((Fintype.card ι : ℝ) * (1 - δ)) ≤ ‖x‖ ∧ ‖x‖ ≤ √((Fintype.card ι : ℝ) * (1 + δ))}

lemma berlinKacQuad_smul (lam : ι → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    berlinKacQuad lam (c • x) = c ^ 2 * berlinKacQuad lam x := by
  simp only [berlinKacQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma abs_berlinKacQuad_le (lam : ι → ℝ) (Λ : ℝ) (hΛ : ∀ i, |lam i| ≤ Λ)
    (x : EuclideanSpace ℝ ι) : |berlinKacQuad lam x| ≤ Λ * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, berlinKacQuad]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
  exact mul_le_mul_of_nonneg_right (hΛ i) (sq_nonneg _)

lemma continuous_berlinKacQuad (lam : ι → ℝ) : Continuous (berlinKacQuad lam) := by
  unfold berlinKacQuad
  fun_prop

/-- Membership in the Euclidean annulus is the squared-norm shell condition. -/
lemma mem_berlinKacEuclidShell (δ : ℝ) (hδ0 : 0 ≤ δ) (x : EuclideanSpace ℝ ι) :
    x ∈ berlinKacEuclidShell ι δ ↔
      (Fintype.card ι : ℝ) * (1 - δ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (1 + δ) := by
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h2 : 0 ≤ (Fintype.card ι : ℝ) * (1 + δ) := mul_nonneg hN (by linarith)
  simp only [berlinKacEuclidShell, mem_ofPred_eq]
  have hx : ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
  rw [hx, Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_le_sqrt_iff h2, ← hx]

/-- The CP-54 shell integral on `ι → ℝ` is the same integral over the Euclidean annulus. -/
theorem berlinKacShellPartition_eq_euclidean (lam : ι → ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) :
    berlinKacShellPartition lam δ =
      ∫ x in berlinKacEuclidShell ι δ, Real.exp ((1 / 2) * berlinKacQuad lam x) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  set e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have hset : e ⁻¹' berlinKacShell ι δ = berlinKacEuclidShell ι δ := by
    ext x
    rw [mem_berlinKacEuclidShell δ hδ0, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [berlinKacShellPartition, ← hmp.setIntegral_preimage_emb e.measurableEmbedding, hset]
  rfl

lemma isCompact_berlinKacEuclidShell (δ : ℝ) : IsCompact (berlinKacEuclidShell ι δ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι))
      (r := √((Fintype.card ι : ℝ) * (1 + δ)))).subset fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    exact hx.2

/-- **Shell versus hard sphere.** With couplings bounded by `Λ` and `0 < δ < 1`, the soft-shell
integral lies between `e^{∓ΛNδ/2}` times the hard-sphere integral times the radial factor. -/
theorem berlinKacShell_hard_bounds [Nonempty ι] (lam : ι → ℝ) (Λ δ : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.exp (-(Λ * (Fintype.card ι : ℝ) * δ / 2)) *
          (berlinKacHardPartition lam * berlinKacRadialFactor ι δ) ≤
        berlinKacShellPartition lam δ ∧
      berlinKacShellPartition lam δ ≤
        Real.exp (Λ * (Fintype.card ι : ℝ) * δ / 2) *
          (berlinKacHardPartition lam * berlinKacRadialFactor ι δ) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ (Classical.arbitrary ι))
  set a : ℝ := √(N * (1 - δ))
  set b : ℝ := √(N * (1 + δ))
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hNpos (by linarith))
  have hab : a ≤ b := Real.sqrt_le_sqrt (by nlinarith)
  set S := berlinKacEuclidShell ι δ
  have hSc : IsCompact S := isCompact_berlinKacEuclidShell δ
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  set Q := berlinKacQuad lam
  have hQc : Continuous Q := continuous_berlinKacQuad lam
  set g : EuclideanSpace ℝ ι → ℝ := fun y => Real.exp (N / 2 * Q y)
  have hpolar : ∫ x in S, g (‖x‖⁻¹ • x) =
      berlinKacHardPartition lam * berlinKacRadialFactor ι δ := by
    have := berlinKac_polar_shell (volume : Measure (EuclideanSpace ℝ ι)) g ha hab
    rw [finrank_euclideanSpace] at this
    exact this
  have hne : ∀ x ∈ S, ‖x‖ ≠ 0 := fun x hx => ne_of_gt (ha.trans_le hx.1)
  have hdir : ContinuousOn (fun x : EuclideanSpace ℝ ι => ‖x‖⁻¹ • x) S :=
    (continuous_norm.continuousOn.inv₀ hne).smul continuousOn_id
  have hint_g : IntegrableOn (fun x => g (‖x‖⁻¹ • x)) S :=
    (Real.continuous_exp.comp_continuousOn
      ((continuous_const.mul hQc).comp_continuousOn hdir)).integrableOn_compact hSc
  have hint_f : IntegrableOn (fun x => Real.exp ((1 / 2) * Q x)) S :=
    (Real.continuous_exp.comp (continuous_const.mul hQc)).continuousOn.integrableOn_compact hSc
  -- pointwise comparison of the exponents
  have hpt : ∀ x ∈ S, |(1 / 2) * Q x - N / 2 * Q (‖x‖⁻¹ • x)| ≤ Λ * N * δ / 2 := by
    intro x hx
    have hx0 := hne x hx
    have hxS := (mem_berlinKacEuclidShell δ hδ0.le x).mp hx
    have hω : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
    have hQx : Q x = ‖x‖ ^ 2 * Q (‖x‖⁻¹ • x) := by
      show berlinKacQuad lam x = ‖x‖ ^ 2 * berlinKacQuad lam (‖x‖⁻¹ • x)
      rw [berlinKacQuad_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
    have hQω : |Q (‖x‖⁻¹ • x)| ≤ Λ := by
      have := abs_berlinKacQuad_le lam Λ hΛ (‖x‖⁻¹ • x)
      rwa [hω, one_pow, mul_one] at this
    have hr : |‖x‖ ^ 2 - N| ≤ N * δ := by
      rw [abs_le]; constructor <;> nlinarith [hxS.1, hxS.2]
    have : (1 / 2) * Q x - N / 2 * Q (‖x‖⁻¹ • x) = (‖x‖ ^ 2 - N) * Q (‖x‖⁻¹ • x) / 2 := by
      rw [hQx]; ring
    rw [this, abs_div, abs_mul, abs_two]
    have := mul_le_mul hr hQω (abs_nonneg _) (by positivity)
    linarith
  rw [berlinKacShellPartition_eq_euclidean lam δ hδ0.le, ← hpolar,
    ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on (hint_g.const_mul _) hint_f hSm fun x hx => ?_
    have := (abs_le.mp (hpt x hx)).1
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine setIntegral_mono_on hint_f (hint_g.const_mul _) hSm fun x hx => ?_
    have := (abs_le.mp (hpt x hx)).2
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

lemma berlinKacHardPartition_nonneg (lam : ι → ℝ) : 0 ≤ berlinKacHardPartition lam :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma berlinKacRadialFactor_nonneg (δ : ℝ) (hδ0 : 0 ≤ δ) : 0 ≤ berlinKacRadialFactor ι δ := by
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine intervalIntegral.integral_nonneg
    (Real.sqrt_le_sqrt (by nlinarith)) fun r hr => pow_nonneg ?_ _
  exact (Real.sqrt_nonneg _).trans hr.1

/-- **Hard-constraint Laplace estimate.** Under the CP-54 saddle hypotheses, the logarithm of
the hard-sphere integral plus the logarithm of the radial factor is the Gaussian saddle
action up to `(|z| + Λ) N δ / 2 + log 2`. -/
theorem berlinKacHard_log_near_action [Nonempty ι] (lam : ι → ℝ) (Λ δ z m : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    0 < berlinKacHardPartition lam ∧ 0 < berlinKacRadialFactor ι δ ∧
      |Real.log (berlinKacHardPartition lam) + Real.log (berlinKacRadialFactor ι δ) -
          berlinKacGaussianAction lam z| ≤
        (|z| + Λ) * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set Zs := berlinKacShellPartition lam δ
  set Zh := berlinKacHardPartition lam
  set ρ := berlinKacRadialFactor ι δ
  obtain ⟨hlo, hup⟩ := berlinKacShell_hard_bounds lam Λ δ hΛ hδ0 hδ1
  have hge := berlinKacShellPartition_ge lam δ z m hm hgap hsaddle hδ0.le hδ1.le
  have hZs : 0 < Zs := by
    refine lt_of_lt_of_le ?_ hge
    refine mul_pos (mul_pos ?_ (Real.exp_pos _)) (Real.exp_pos _)
    linarith
  have hZhρ : 0 < Zh * ρ := by
    by_contra hcon
    have h0 : Zh * ρ = 0 :=
      le_antisymm (not_lt.mp hcon)
        (mul_nonneg (berlinKacHardPartition_nonneg lam) (berlinKacRadialFactor_nonneg δ hδ0.le))
    rw [h0, mul_zero] at hup
    linarith
  have hZh : 0 < Zh := lt_of_le_of_ne (berlinKacHardPartition_nonneg lam) fun h => by
    rw [← h, zero_mul] at hZhρ; exact lt_irrefl _ hZhρ
  have hρ : 0 < ρ := lt_of_le_of_ne (berlinKacRadialFactor_nonneg δ hδ0.le) fun h => by
    rw [← h, mul_zero] at hZhρ; exact lt_irrefl _ hZhρ
  refine ⟨hZh, hρ, ?_⟩
  have hlog := berlinKacShellPartition_log_near_action lam δ z m hm hgap hsaddle hδ0.le hδ1.le
    hlarge
  have h1 : Real.log Zs ≤ Λ * N * δ / 2 + (Real.log Zh + Real.log ρ) := by
    have := Real.log_le_log hZs hup
    rwa [Real.log_mul (Real.exp_pos _).ne' hZhρ.ne', Real.log_exp,
      Real.log_mul hZh.ne' hρ.ne'] at this
  have h2 : -(Λ * N * δ / 2) + (Real.log Zh + Real.log ρ) ≤ Real.log Zs := by
    have := Real.log_le_log (mul_pos (Real.exp_pos _) hZhρ) hlo
    rwa [Real.log_mul (Real.exp_pos _).ne' hZhρ.ne', Real.log_exp,
      Real.log_mul hZh.ne' hρ.ne'] at this
  rw [abs_le] at hlog ⊢
  constructor <;> nlinarith [hlog.1, hlog.2]

/-- Closed form of the radial factor: `(b^N - a^N) / N` with `a = √(N(1-δ))`, `b = √(N(1+δ))`. -/
theorem berlinKacRadialFactor_eq [Nonempty ι] (δ : ℝ) :
    berlinKacRadialFactor ι δ =
      (√((Fintype.card ι : ℝ) * (1 + δ)) ^ Fintype.card ι -
        √((Fintype.card ι : ℝ) * (1 - δ)) ^ Fintype.card ι) / Fintype.card ι := by
  have hk : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have hk' : ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 = Fintype.card ι := by exact_mod_cast hk
  rw [berlinKacRadialFactor, integral_pow, hk, hk']

/-- Two-sided bound on the radial factor for `N ≥ 2`, `0 ≤ δ`:
`2 δ (√N)^N / N ≤ ρ ≤ (√(N(1+δ)))^N / N`. -/
theorem berlinKacRadialFactor_bounds [Nonempty ι] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hN2 : 2 ≤ Fintype.card ι) :
    2 * δ * √(Fintype.card ι : ℝ) ^ Fintype.card ι / Fintype.card ι ≤
        berlinKacRadialFactor ι δ ∧
      berlinKacRadialFactor ι δ ≤
        √((Fintype.card ι : ℝ) * (1 + δ)) ^ Fintype.card ι / Fintype.card ι := by
  rw [berlinKacRadialFactor_eq]
  set n := Fintype.card ι
  set N : ℝ := (n : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set a := √(N * (1 - δ))
  set b := √(N * (1 + δ))
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (by nlinarith)
  have ha2 : a ^ 2 = N * (1 - δ) := Real.sq_sqrt (mul_nonneg hNpos.le (by linarith))
  have hb2 : b ^ 2 = N * (1 + δ) := Real.sq_sqrt (mul_nonneg hNpos.le (by linarith))
  have hsb : √N ≤ b := Real.sqrt_le_sqrt (by nlinarith)
  have hsN2 : √N ^ 2 = N := Real.sq_sqrt hNpos.le
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  constructor
  · apply div_le_div_of_nonneg_right _ hNpos.le
    have h1 : b ^ n = b ^ k * b ^ 2 := by rw [hk, pow_add]
    have h2 : a ^ n = a ^ k * a ^ 2 := by rw [hk, pow_add]
    have h3 : √N ^ n = √N ^ k * √N ^ 2 := by rw [hk, pow_add]
    have hak : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha0 hab k
    have hsk : √N ^ k ≤ b ^ k := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsb k
    rw [h1, h2, h3, ha2, hb2, hsN2]
    nlinarith [mul_le_mul_of_nonneg_right hak (mul_nonneg hNpos.le (by linarith : 0 ≤ 1 - δ)),
      mul_le_mul_of_nonneg_right hsk (mul_nonneg hNpos.le hδ0)]
  · apply div_le_div_of_nonneg_right _ hNpos.le
    linarith [pow_nonneg ha0 n]

/-- **Explicit hard-constraint estimate** (`N ≥ 2`): the radial factor replaced by
`(N/2) log N`,
`|log Z_hard + (N/2) log N - Φ(z)| ≤ (|z| + Λ + 1) N δ / 2 + log 2 + log (N / (2δ))`. -/
theorem berlinKacHard_log_near_action_explicit [Nonempty ι] (lam : ι → ℝ) (Λ δ z m : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card ι)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (berlinKacHardPartition lam) +
          (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) -
          berlinKacGaussianAction lam z| ≤
      (|z| + Λ + 1) * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 +
        Real.log ((Fintype.card ι : ℝ) / (2 * δ)) := by
  obtain ⟨_, hρ, hmain⟩ :=
    berlinKacHard_log_near_action lam Λ δ z m hΛ hm hgap hsaddle hδ0 hδ1 hlarge
  obtain ⟨hlo, hup⟩ := berlinKacRadialFactor_bounds (ι := ι) δ hδ0.le hδ1.le hN2
  have hN2' : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN2
  set n := Fintype.card ι
  set N : ℝ := (n : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set ρ := berlinKacRadialFactor ι δ
  have hsN : 0 < √N := Real.sqrt_pos.mpr hNpos
  have hlogsN : Real.log (√N) = Real.log N / 2 := by
    rw [Real.log_sqrt hNpos.le]
  -- lower bound on log ρ
  have hL1 : Real.log (2 * δ) + N / 2 * Real.log N - Real.log N ≤ Real.log ρ := by
    have hpos : 0 < 2 * δ * √N ^ n / N := by positivity
    have := Real.log_le_log hpos hlo
    rw [Real.log_div (by positivity) hNpos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hlogsN] at this
    linarith
  -- upper bound on log ρ
  have hL2 : Real.log ρ ≤ N / 2 * Real.log N + N * δ / 2 - Real.log N := by
    have hb : 0 < √(N * (1 + δ)) := Real.sqrt_pos.mpr (by nlinarith)
    have := Real.log_le_log hρ hup
    rw [Real.log_div (by positivity) hNpos.ne', Real.log_pow,
      Real.log_sqrt (by nlinarith), Real.log_mul hNpos.ne' (by linarith)] at this
    have hl : Real.log (1 + δ) ≤ δ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ); linarith
    nlinarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hq : Real.log (N / (2 * δ)) = Real.log N - Real.log (2 * δ) :=
    Real.log_div hNpos.ne' (by positivity)
  have h2δ : Real.log (2 * δ) ≤ Real.log N := Real.log_le_log (by positivity) (by linarith)
  have hNd : 0 ≤ N * δ := mul_nonneg hNpos.le hδ0.le
  rw [abs_le] at hmain ⊢
  rw [hq]
  obtain ⟨hm1, hm2⟩ := hmain
  constructor
  · nlinarith
  · nlinarith

end Hard

-- ==== appended: R-LEDGER-G (Claude Opus 5.5 medium, 2026-12-25) ====

section Rotation

open Matrix

/-- **Rotation invariance of the surface measure** on the unit sphere of `EuclideanSpace ℝ ι`:
for every linear isometry `L`, `∫ h (L ω) dσ = ∫ h ω dσ`. Proof: both sides times
`∫_1^2 r^(N-1) dr` are annulus integrals (`berlinKac_polar_shell`), and `L` preserves
the annulus and Lebesgue measure. -/
theorem berlinKac_toSphere_integral_isometry {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → ℝ) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1, h (L ω)
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1, h ω
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
  set S : Set (EuclideanSpace ℝ ι) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} with hSdef
  have hρ : 0 < ∫ r in (1 : ℝ)..2, r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_pow _).intervalIntegrable 1 2) (fun r hr => pow_pos (by linarith [hr.1]) _)
      (by norm_num)
  have h1 := berlinKac_polar_shell (volume : Measure (EuclideanSpace ℝ ι)) (fun x => h (L x))
    one_pos one_le_two
  have h2 := berlinKac_polar_shell (volume : Measure (EuclideanSpace ℝ ι)) h one_pos one_le_two
  have hpre : L ⁻¹' S = S := by
    ext x; simp [hSdef]
  have hsame : ∫ x in S, h (L (‖x‖⁻¹ • x)) = ∫ x in S, h (‖x‖⁻¹ • x) := by
    rw [← (L.measurePreserving).setIntegral_preimage_emb
      L.toHomeomorph.measurableEmbedding (fun y => h (‖y‖⁻¹ • y)) S, hpre]
    refine setIntegral_congr_fun ?_ fun x _ => ?_
    · exact (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    · simp only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.map_smul]
  rw [hsame, h2] at h1
  exact (mul_right_cancel₀ hρ.ne' h1).symm

/-- The quadratic form of a real symmetric matrix in its orthonormal eigenbasis:
`x ⬝ A x = ∑ λᵢ ⟨vᵢ, x⟩²`. -/
theorem berlinKac_dot_mulVec_eq_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x) =
      berlinKacQuad hA.eigenvalues (hA.eigenvectorBasis.repr x) := by
  set B := hA.eigenvectorBasis
  have hdot : ∀ i, WithLp.ofLp x ⬝ᵥ WithLp.ofLp (B i) = B.repr x i := by
    intro i
    rw [B.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hx : WithLp.ofLp x = ∑ i, B.repr x i • WithLp.ofLp (B i) := by
    conv_lhs => rw [← B.sum_repr x]
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
  have hAx : A *ᵥ WithLp.ofLp x = ∑ i, (B.repr x i * hA.eigenvalues i) • WithLp.ofLp (B i) := by
    rw [hx, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul, mul_comm]
  rw [hAx, dotProduct_sum]
  simp only [dotProduct_smul, hdot, smul_eq_mul, berlinKacQuad]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Matrix form of the hard-sphere partition integral.** For a real symmetric coupling
matrix `A`, `∫_{‖ω‖=1} exp ((N/2) ω ⬝ A ω) dσ` equals the diagonal-coupling integral
`berlinKacHardPartition` at the eigenvalues of `A`. -/
theorem berlinKacHard_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1,
        Real.exp ((Fintype.card ι : ℝ) / 2 *
          (WithLp.ofLp (ω : EuclideanSpace ℝ ι) ⬝ᵥ (A *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ ι))))
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      berlinKacHardPartition hA.eigenvalues := by
  simp_rw [berlinKac_dot_mulVec_eq_quad A hA]
  exact berlinKac_toSphere_integral_isometry hA.eigenvectorBasis.repr
    (fun y => Real.exp ((Fintype.card ι : ℝ) / 2 * berlinKacQuad hA.eigenvalues y))

end Rotation

end Coelestis.CriticalPhenomena
