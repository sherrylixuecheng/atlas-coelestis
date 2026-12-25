import Coelestis.ParticlePhysics.YangMillsConstantBackground
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

set_option autoImplicit false

/-!
# PP-13: regularised mode sums, general constant backgrounds and the matching condition

Fourth step of the PP-13 derivation chain; it removes three inputs left by
`YangMillsConstantBackground`.

1. **Continuum limit of the mode sum.** On a circle of length `L` the explicit mode sum
   `(1/L) Σ_{n∈ℤ} e^{-s(2πn/L)²}` equals `(4πs)^{-1/2} θ(L²/(4πs))` by Poisson summation
   (`circleHeatTrace_eq`), and `θ → 1` (`thetaSum_tendsto_one`), so the mode sum tends to the
   Gaussian integral (`circleHeatTrace_tendsto`). For the constant background on a Landau plane
   times a free torus of side `L`, the proper-time-regularised one-loop action density
   `-½ ∫_{1/Λ²}^{1/μ²} ds/s K_L(s)` converges as `L → ∞` to the continuum action
   (`modeAction_tendsto`, dominated convergence). Its `Λ`-dependence is `Λ ∂Γ/∂Λ = -K(1/Λ²)`
   (`continuumAction_hasDerivAt`) and, after the quartic and quadratic power terms,
   `16π² Λ ∂Γ/∂Λ → -a₂` (`continuumAction_log_coefficient`): the coefficient of `log(Λ²/μ²)` is
   `-a₂/(32π²)` with `a₂ = seeleyDeWittA2`.
2. **General covariantly constant backgrounds.** Covariant constancy forces commuting curvature
   components (`covariantlyConstant_commute`); commuting Hermitian matrices are simultaneously
   unitarily diagonalisable (`exists_unitary_simultaneous_diag`, from Mathlib's joint
   eigenspaces); the Seeley–DeWitt density is unitarily invariant (`seeleyDeWittA2_unitary_conj`);
   hence every such background reduces to Cartan charge sectors with the same `a₂`
   (`covariantlyConstant_cartan_reduction`, `seeleyDeWittA2_diagonal`). Fields in two planes are
   handled by the product of plane factors (`twoPlane_a2`, `twoPlane_heatKernel_coefficient`,
   `twoPlane_component_spectral`).
3. **Matching.** The renormalisation condition `1/g(μ)² = 1/g₀² + (b₀/(8π²)) log(μ/Λ)` is
   equivalent to `g(Λ) = g₀` with `μ dg/dμ = -b₀ g³/(16π²)` (`matching_iff_beta`); the
   definition `effectiveInvCouplingSq` is this condition with `b₀ = 2C`
   (`effectiveInvCouplingSq_eq_matching`).

4. **Mode-by-mode form.** For positive Landau fields, the mode-sum heat trace is the explicit
   sum of `e^{-sλ}` over sectors and torus modes `(n, m₃, m₄)` with degeneracy weight `b/(2πL²)`
   (`hasSum_sector_modes`, `hasSum_modeHeatTrace`); exchanging that sum with the proper-time
   integral (dominated convergence for series, nonnegative integrands) writes the regularised
   action as the sum of per-mode weights `-½ ∫ ds/s e^{-sλ}` (`modeAction_eq_sum_modeWeights`),
   and each weight differs from the reference weight by `½ log λ` once the cut-offs are removed
   (`modeWeight_sub_tendsto`, Frullani).

Setting: natural units, flat Euclidean four dimensions; the Landau plane is the exact
flux-quantised torus of PP-10; the free plane is a square torus of side `L → ∞`.
Not covered here: the orthogonal normal form of one sector's field strength (proved in
`YangMillsSectorNormalForm`), and the limit of the Landau-plane torus at non-quantised sizes.
-/

namespace Coelestis.ParticlePhysics

open Filter Topology Real

/-- Jacobi theta sum `θ(t) = Σ_{n ∈ ℤ} e^{-π t n²}`. -/
noncomputable def thetaSum (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * t * (n : ℝ) ^ 2)

private lemma summable_theta_bound (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Summable fun n : ℤ => Real.exp (-π * t₀ * (n : ℝ) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 ht₀ 0
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  ring_nf

private lemma theta_term_le {t₀ t : ℝ} (ht : t₀ ≤ t) (n : ℤ) :
    Real.exp (-π * t * (n : ℝ) ^ 2) ≤ Real.exp (-π * t₀ * (n : ℝ) ^ 2) := by
  apply Real.exp_le_exp.mpr
  have := sq_nonneg (n : ℝ)
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) this]

/-- `θ` is antitone on `t > 0`. -/
theorem thetaSum_le {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) : thetaSum t ≤ thetaSum t₀ :=
  Summable.tsum_le_tsum (fun n => theta_term_le ht n)
    ((summable_theta_bound t₀ ht₀).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (fun n => theta_term_le ht n)) (summable_theta_bound t₀ ht₀)

/-- `θ(t) ≥ 1` (the `n = 0` term). -/
theorem one_le_thetaSum {t : ℝ} (ht : 0 < t) : 1 ≤ thetaSum t := by
  have h := (summable_theta_bound t ht).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  simpa [thetaSum] using h

/-- `θ(t) → 1` as `t → ∞`: only the `n = 0` term survives. -/
theorem thetaSum_tendsto_one : Tendsto thetaSum atTop (𝓝 1) := by
  have hLim : ∀ n : ℤ, Tendsto (fun t : ℝ => Real.exp (-π * t * (n : ℝ) ^ 2)) atTop
      (𝓝 (if n = 0 then 1 else 0)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ite_false]
      have hpos : 0 < π * (n : ℝ) ^ 2 := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        positivity
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hpos)
      refine h.congr fun t => ?_
      simp only [Function.comp, id]
      ring_nf
  have h := tendsto_tsum_of_dominated_convergence (summable_theta_bound 1 one_pos) hLim ?_
  · have hOne : ∑' n : ℤ, (if n = 0 then (1 : ℝ) else 0) = 1 := tsum_ite_eq 0 1
    rw [hOne] at h
    exact h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht n
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact theta_term_le ht n

/-- Heat trace per unit length of `-d²/dx²` on a circle of length `L`: the explicit mode sum
  `(1/L) Σ_{n ∈ ℤ} e^{-s (2πn/L)²}`. -/
noncomputable def circleHeatTrace (L s : ℝ) : ℝ :=
  1 / L * ∑' n : ℤ, Real.exp (-(s * (2 * π * n / L) ^ 2))

/-- Poisson summation: the circle mode sum is the continuum value times a theta factor,
  `(1/√(4πs)) θ(L²/(4πs))`. -/
theorem circleHeatTrace_eq {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    circleHeatTrace L s = 1 / Real.sqrt (4 * π * s) * thetaSum (L ^ 2 / (4 * π * s)) := by
  have ha : 0 < 4 * π * s / L ^ 2 := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hTerm : ∀ n : ℤ, Real.exp (-(s * (2 * π * n / L) ^ 2)) =
      Real.exp (-π * (4 * π * s / L ^ 2) * (n : ℝ) ^ 2) := by
    intro n; congr 1; field_simp; ring
  have hTerm2 : ∀ n : ℤ, Real.exp (-π / (4 * π * s / L ^ 2) * (n : ℝ) ^ 2) =
      Real.exp (-π * (L ^ 2 / (4 * π * s)) * (n : ℝ) ^ 2) := by
    intro n; congr 1; field_simp
  rw [circleHeatTrace, thetaSum]
  simp_rw [hTerm]
  rw [h]
  simp_rw [hTerm2]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ L ^ 2),
    Real.sqrt_sq hL.le]
  have hq : 0 < Real.sqrt (4 * π * s) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- **Riemann-sum limit of the mode sum**: as `L → ∞` the circle heat trace per length tends to
  the Gaussian-integral value `1/√(4πs)`. -/
theorem circleHeatTrace_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L => circleHeatTrace L s) atTop (𝓝 (1 / Real.sqrt (4 * π * s))) := by
  have hArg : Tendsto (fun L : ℝ => L ^ 2 / (4 * π * s)) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
  have h := (thetaSum_tendsto_one.comp hArg).const_mul (1 / Real.sqrt (4 * π * s))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [circleHeatTrace_eq hL hs]
  rfl

/-- `planeFactor b` is continuous for `s > 0`. -/
private lemma planeFactor_continuousOn (b : ℝ) : ContinuousOn (planeFactor b) (Set.Ioi 0) := by
  by_cases hb : b = 0
  · have hConst : planeFactor b = fun _ => 1 := by funext s; simp [planeFactor, hb]
    rw [hConst]; exact continuousOn_const
  · have hForm : planeFactor b = fun s => s * b / Real.sinh (s * b) := by
      funext s; simp [planeFactor, hb]
    rw [hForm]
    refine ((continuous_id.mul continuous_const).continuousOn).div
      ((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousOn) ?_
    intro s hs
    have hs : (0 : ℝ) < s := hs
    show Real.sinh (s * b) ≠ 0
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · exact (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hs hneg)).ne
    · exact (Real.sinh_pos_iff.mpr (mul_pos hs hpos)).ne'

private lemma constantBackgroundHeatTrace_continuousOn {k : ℕ} (b e : Fin k → ℝ) :
    ContinuousOn (constantBackgroundHeatTrace b e) (Set.Ioi 0) := by
  unfold constantBackgroundHeatTrace
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hDen : ContinuousOn (fun s : ℝ => 4 * π * s) (Set.Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hNe : ∀ s ∈ Set.Ioi (0 : ℝ), 4 * π * s ≠ 0 := fun s hs => by
    have : (0 : ℝ) < s := hs; positivity
  refine ((((planeFactor_continuousOn (b j)).div hDen hNe).mul
    (continuousOn_const.div hDen hNe))).mul ?_
  exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn

/-- The explicit mode sum on `T² × T²_L`: Landau plane (exact per area under flux quantization,
  `landau_plane_heat_trace`) times the free plane as a square torus of side `L` (two circle mode
  sums), times the spin factor. -/
noncomputable def modeHeatTrace {k : ℕ} (b e : Fin k → ℝ) (L s : ℝ) : ℝ :=
  ∑ j, planeFactor (b j) s / (4 * π * s) * circleHeatTrace L s ^ 2 * Real.exp (s * e j)

theorem modeHeatTrace_eq {k : ℕ} (b e : Fin k → ℝ) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    modeHeatTrace b e L s =
      thetaSum (L ^ 2 / (4 * π * s)) ^ 2 * constantBackgroundHeatTrace b e s := by
  unfold modeHeatTrace constantBackgroundHeatTrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circleHeatTrace_eq hL hs, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- As the free-plane torus grows, the mode-sum heat trace tends to the continuum one. -/
theorem modeHeatTrace_tendsto {k : ℕ} (b e : Fin k → ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L => modeHeatTrace b e L s) atTop (𝓝 (constantBackgroundHeatTrace b e s)) := by
  have hArg : Tendsto (fun L : ℝ => L ^ 2 / (4 * π * s)) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
  have h := ((thetaSum_tendsto_one.comp hArg).pow 2).mul_const (constantBackgroundHeatTrace b e s)
  rw [one_pow, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [modeHeatTrace_eq b e hL hs]
  rfl

/-- Proper-time regularised one-loop action density of the mode sum, `-½ ∫_{1/Λ²}^{1/μ²} ds/s K_L(s)`. -/
noncomputable def modeAction {k : ℕ} (b e : Fin k → ℝ) (L Λ μ : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in (1 / Λ ^ 2)..(1 / μ ^ 2), s⁻¹ * modeHeatTrace b e L s

/-- The continuum counterpart, with the heat trace derived from the spectrum. -/
noncomputable def continuumAction {k : ℕ} (b e : Fin k → ℝ) (Λ μ : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in (1 / Λ ^ 2)..(1 / μ ^ 2), s⁻¹ * constantBackgroundHeatTrace b e s

private lemma uIcc_subset_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : Set.uIcc a c ⊆ Set.Ioi 0 := by
  intro x hx
  rw [Set.mem_uIcc] at hx
  show 0 < x
  rcases hx with h | h
  · linarith [h.1]
  · linarith [h.1]

private lemma theta_factor_continuousOn {L a c : ℝ} (hL : 0 < L) (ha : 0 < a) (hc : 0 < c) :
    ContinuousOn (fun s => thetaSum (L ^ 2 / (4 * π * s))) (Set.uIcc a c) := by
  set m := max a c
  have hm : 0 < m := lt_max_of_lt_left ha
  have ht₀ : 0 < L ^ 2 / (4 * π * m) := by positivity
  refine continuousOn_tsum (u := fun n : ℤ => Real.exp (-π * (L ^ 2 / (4 * π * m)) * (n : ℝ) ^ 2))
    (fun n => ?_) (summable_theta_bound _ ht₀) (fun n s hs => ?_)
  · have hInner : ContinuousOn (fun s : ℝ => L ^ 2 / (4 * π * s)) (Set.uIcc a c) :=
      continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
        (fun s hs => by
          have h0 : (0:ℝ) < s := uIcc_subset_Ioi ha hc hs
          show 4 * π * s ≠ 0
          positivity)
    exact Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul hInner)).mul continuousOn_const)
  · have hs0 : (0 : ℝ) < s := uIcc_subset_Ioi ha hc hs
    have hsm : s ≤ m := by
      rw [Set.mem_uIcc] at hs
      rcases hs with h | h
      · exact h.2.trans (le_max_right a c)
      · exact h.2.trans (le_max_left a c)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply theta_term_le
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [Real.pi_pos]

/-- **Continuum limit of the regularised mode sum.** For fixed cut-offs `Λ, μ > 0` the
  proper-time-regularised one-loop action density of the explicit mode sum converges, as the
  torus grows, to the continuum action built from the spectral heat trace. -/
theorem modeAction_tendsto {k : ℕ} (b e : Fin k → ℝ) {Λ μ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun L => modeAction b e L Λ μ) atTop (𝓝 (continuumAction b e Λ μ)) := by
  set a : ℝ := 1 / Λ ^ 2
  set c : ℝ := 1 / μ ^ 2
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  set m := max a c
  have hm : 0 < m := lt_max_of_lt_left ha
  set G : ℝ → ℝ := fun s => s⁻¹ * constantBackgroundHeatTrace b e s
  have hG : ContinuousOn G (Set.uIcc a c) :=
    (continuousOn_inv₀.mono (fun x hx => (ne_of_gt (uIcc_subset_Ioi ha hc hx)))).mul
      ((constantBackgroundHeatTrace_continuousOn b e).mono (uIcc_subset_Ioi ha hc))
  have hIoc : ∀ s ∈ Set.uIoc a c, 0 < s ∧ s ≤ m := by
    intro s hs
    rw [Set.uIoc, Set.mem_Ioc] at hs
    exact ⟨lt_of_le_of_lt (le_min ha.le hc.le) hs.1, hs.2⟩
  have hEq : ∀ L, 0 < L → ∀ s, 0 < s →
      s⁻¹ * modeHeatTrace b e L s = thetaSum (L ^ 2 / (4 * π * s)) ^ 2 * G s := by
    intro L hL s hs
    rw [modeHeatTrace_eq b e hL hs]; simp only [G]; ring
  have hLim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := a) (b := c) (l := atTop)
    (F := fun L s => s⁻¹ * modeHeatTrace b e L s) (f := G)
    (fun s => thetaSum (1 / (4 * π * m)) ^ 2 * |G s|) ?_ ?_ ?_ ?_
  · have h := hLim.const_mul (-(1 / 2 : ℝ))
    exact h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hC : ContinuousOn (fun s => thetaSum (L ^ 2 / (4 * π * s)) ^ 2 * G s) (Set.uIcc a c) :=
      ((theta_factor_continuousOn hL ha hc).pow 2).mul hG
    refine ((hC.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (MeasureTheory.ae_of_all _ fun s hs => ?_)
    exact (hEq L hL s (hIoc s hs).1).symm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    refine MeasureTheory.ae_of_all _ fun s hs => ?_
    obtain ⟨hs0, hsm⟩ := hIoc s hs
    rw [hEq L (by linarith) s hs0, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : 1 / (4 * π * m) ≤ L ^ 2 / (4 * π * s) := by
      apply div_le_div₀ (by nlinarith) (by nlinarith) (by positivity)
      nlinarith [Real.pi_pos]
    have hθ := thetaSum_le (by positivity) h1
    have hθ1 := one_le_thetaSum (show 0 < L ^ 2 / (4 * π * s) by positivity)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by linarith) hθ 2
  · exact (continuousOn_const.mul hG.abs).intervalIntegrable
  · refine MeasureTheory.ae_of_all _ fun s hs => ?_
    obtain ⟨hs0, -⟩ := hIoc s hs
    have h := (modeHeatTrace_tendsto b e hs0).const_mul s⁻¹
    exact h

/-- Proper-time FTC: `Λ ∂Γ/∂Λ = -K(1/Λ²)` for the continuum action. -/
theorem continuumAction_hasDerivAt {k : ℕ} (b e : Fin k → ℝ) {Λ μ : ℝ} (hΛ : 0 < Λ)
    (hμ : 0 < μ) :
    HasDerivAt (fun Λ' => continuumAction b e Λ' μ)
      (-constantBackgroundHeatTrace b e (1 / Λ ^ 2) / Λ) Λ := by
  set G : ℝ → ℝ := fun s => s⁻¹ * constantBackgroundHeatTrace b e s
  have hG : ContinuousOn G (Set.Ioi 0) :=
    (continuousOn_inv₀.mono (fun x hx => ne_of_gt hx)).mul
      (constantBackgroundHeatTrace_continuousOn b e)
  have ha : (0 : ℝ) < 1 / Λ ^ 2 := by positivity
  have hc : (0 : ℝ) < 1 / μ ^ 2 := by positivity
  have hFTC := intervalIntegral.integral_hasDerivAt_left (f := G) (b := 1 / μ ^ 2)
    ((hG.mono (uIcc_subset_Ioi ha hc)).intervalIntegrable)
    (hG.stronglyMeasurableAtFilter isOpen_Ioi _ ha)
    (hG.continuousAt (Ioi_mem_nhds ha))
  have hInv : HasDerivAt (fun Λ' : ℝ => 1 / Λ' ^ 2) (-(2 * Λ) / (Λ ^ 2) ^ 2) Λ := by
    have h0 := (hasDerivAt_pow 2 Λ).inv (pow_ne_zero 2 hΛ.ne')
    have hFun : (fun Λ' : ℝ => 1 / Λ' ^ 2) = (fun x : ℝ => x ^ 2)⁻¹ := by
      funext x; simp [one_div]
    rw [hFun]
    convert h0 using 1
    simp
  have h := (hFTC.comp Λ hInv).const_mul (-(1 / 2 : ℝ))
  convert h using 1
  · funext Λ'
    simp only [continuumAction, Function.comp, G]
  · simp only [G]
    field_simp

/-- **The `log Λ` coefficient of the regularised action is the spectral `a₂`.** After removing
  the quartic and quadratic power divergences,
  `16π² Λ ∂Γ/∂Λ + kΛ⁴ + Λ² Σe → -a₂` with `a₂ = Σ_j (-b_j²/6 + e_j²/2) = seeleyDeWittA2 Ω E`;
  i.e. `Γ = -(a₂/(32π²)) log(Λ²/μ²) + power terms + o(1)`. -/
theorem continuumAction_log_coefficient {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun Λ : ℝ => 16 * π ^ 2 * (-constantBackgroundHeatTrace b e (1 / Λ ^ 2)) +
        k * Λ ^ 4 + Λ ^ 2 * ∑ j, e j) atTop (𝓝 (-∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2))) := by
  have hS : Tendsto (fun Λ : ℝ => 1 / Λ ^ 2) atTop (𝓝[>] 0) := by
    have := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
    refine this.congr fun Λ => ?_
    simp [one_div]
  have h := ((constantBackground_a2 b e).comp hS).neg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  simp only [Function.comp]
  have hΛ2 : (Λ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma planeFactor_tendsto_one (b : ℝ) : Tendsto (planeFactor b) (𝓝[>] 0) (𝓝 1) := by
  have hSq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have h := ((hSq.mul (planeFactor_tendsto b)).add_const 1)
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s from hs).ne'
  field_simp
  ring

/-- `16π² s²` times the heat-trace density for a constant abelian background with field
  strengths `b j` in the `0–1` plane and `c j` in the `2–3` plane (both Landau planes). -/
noncomputable def twoPlaneHeatTrace {k : ℕ} (b c e : Fin k → ℝ) (s : ℝ) : ℝ :=
  ∑ j, planeFactor (b j) s / (4 * π * s) * (planeFactor (c j) s / (4 * π * s)) *
    Real.exp (s * e j)

/-- Two-plane spectral coefficient: `Σ_j (-b_j²/6 - c_j²/6 + e_j²/2)`. -/
theorem twoPlane_a2 {k : ℕ} (b c e : Fin k → ℝ) :
    Tendsto (fun s => (16 * π ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
        - s * ∑ j, e j) / s ^ 2) (𝓝[>] 0)
      (𝓝 (∑ j, (-b j ^ 2 / 6 - c j ^ 2 / 6 + e j ^ 2 / 2))) := by
  have hX : ∀ j, Tendsto (fun s : ℝ => Real.exp (s * e j)) (𝓝[>] 0) (𝓝 1) := by
    intro j
    have := ((continuous_id.mul continuous_const).rexp.tendsto (0 : ℝ)
      (f := fun s : ℝ => Real.exp (s * e j))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hTerm : ∀ j, Tendsto (fun s => (Real.exp (s * e j) - 1 - s * e j) / s ^ 2 +
      (planeFactor (b j) s - 1) / s ^ 2 * planeFactor (c j) s * Real.exp (s * e j) +
      (planeFactor (c j) s - 1) / s ^ 2 * Real.exp (s * e j)) (𝓝[>] 0)
      (𝓝 (-b j ^ 2 / 6 - c j ^ 2 / 6 + e j ^ 2 / 2)) := by
    intro j
    have h := ((tendsto_exp_second_order (e j)).add
      (((planeFactor_tendsto (b j)).mul (planeFactor_tendsto_one (c j))).mul (hX j))).add
      ((planeFactor_tendsto (c j)).mul (hX j))
    convert h using 2
    ring
  refine (tendsto_finsetSum Finset.univ fun j _ => hTerm j).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s from hs).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hK : 16 * π ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s =
      ∑ j, planeFactor (b j) s * planeFactor (c j) s * Real.exp (s * e j) := by
    rw [twoPlaneHeatTrace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [hK, show (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) by simp, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- Curvature of a constant abelian background with field `b` in the `0–1` plane and `c` in the
  `2–3` plane. -/
noncomputable def twoPlaneCurvature {k : ℕ} (b c : Fin k → ℝ) (μ ν : Fin 4) :
    Matrix (Fin k) (Fin k) ℂ :=
  if μ = 0 ∧ ν = 1 then Matrix.diagonal (fun j => -Complex.I * b j)
  else if μ = 1 ∧ ν = 0 then Matrix.diagonal (fun j => Complex.I * b j)
  else if μ = 2 ∧ ν = 3 then Matrix.diagonal (fun j => -Complex.I * c j)
  else if μ = 3 ∧ ν = 2 then Matrix.diagonal (fun j => Complex.I * c j) else 0

theorem seeleyDeWittA2_twoPlane {k : ℕ} (b c e : Fin k → ℝ) :
    seeleyDeWittA2 (twoPlaneCurvature b c) (Matrix.diagonal fun j => (e j : ℂ)) =
      ((∑ j, (-b j ^ 2 / 6 - c j ^ 2 / 6 + e j ^ 2 / 2) : ℝ) : ℂ) := by
  simp only [seeleyDeWittA2, Fin.sum_univ_four, twoPlaneCurvature]
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((b j : ℂ) ^ 2 / 6 + (c j : ℂ) ^ 2 / 6) * Complex.I_sq

/-- Two-plane heat-kernel coefficient equals `seeleyDeWittA2`. -/
theorem twoPlane_heatKernel_coefficient {k : ℕ} (b c e : Fin k → ℝ) :
    Tendsto (fun s => (((16 * π ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
        - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (seeleyDeWittA2 (twoPlaneCurvature b c) (Matrix.diagonal fun j => (e j : ℂ)))) := by
  rw [seeleyDeWittA2_twoPlane]
  exact (Complex.continuous_ofReal.tendsto _).comp (twoPlane_a2 b c e)

/-- **Renormalisation condition ⇔ beta function.** For a positive differentiable coupling
  `g(μ)` on `μ > 0`, the matching condition `1/g(μ)² = 1/g₀² + (b₀/(8π²)) log(μ/Λ)` holds for all
  `μ > 0` iff `g(Λ) = g₀` and `μ dg/dμ = -b₀ g³/(16π²)` for all `μ > 0`. -/
theorem matching_iff_beta (g g' : ℝ → ℝ) (g₀ Λ b₀ : ℝ) (hg₀ : 0 < g₀) (hΛ : 0 < Λ)
    (hPos : ∀ μ, 0 < μ → 0 < g μ) (hDeriv : ∀ μ, 0 < μ → HasDerivAt g (g' μ) μ) :
    (∀ μ, 0 < μ → 1 / g μ ^ 2 = 1 / g₀ ^ 2 + b₀ / (8 * π ^ 2) * Real.log (μ / Λ)) ↔
      (g Λ = g₀ ∧ ∀ μ, 0 < μ → μ * g' μ = -b₀ * g μ ^ 3 / (16 * π ^ 2)) := by
  -- derivative of `h(μ) = 1/g² - (b₀/(8π²)) log(μ/Λ)`
  have hH : ∀ μ, 0 < μ → HasDerivAt (fun x => 1 / g x ^ 2 - b₀ / (8 * π ^ 2) * Real.log (x / Λ))
      (-(2 * g μ * g' μ) / (g μ ^ 2) ^ 2 - b₀ / (8 * π ^ 2) * (1 / μ)) μ := by
    intro μ hμ
    have h1 : HasDerivAt (fun x => 1 / g x ^ 2) (-(2 * g μ * g' μ) / (g μ ^ 2) ^ 2) μ := by
      have := ((hDeriv μ hμ).pow 2).inv (pow_ne_zero 2 (hPos μ hμ).ne')
      convert this using 1
      · funext x; simp [one_div]
      · simp only [Pi.pow_apply]; push_cast; ring
    have h2 : HasDerivAt (fun x => Real.log (x / Λ)) (1 / μ) μ := by
      have := ((hasDerivAt_id' μ).div_const Λ).log (by positivity)
      convert this using 1
      field_simp
    exact h1.sub (h2.const_mul _)
  constructor
  · intro hMatch
    refine ⟨?_, fun μ hμ => ?_⟩
    · have h := hMatch Λ hΛ
      rw [div_self hΛ.ne', Real.log_one, mul_zero, add_zero] at h
      have hgΛ := hPos Λ hΛ
      have hsq : g Λ ^ 2 = g₀ ^ 2 := by
        field_simp at h
        linarith
      exact (pow_left_inj₀ hgΛ.le hg₀.le two_ne_zero).mp hsq
    · -- `h` is constant on a neighbourhood, so its derivative vanishes
      have hEq : (fun x => 1 / g x ^ 2 - b₀ / (8 * π ^ 2) * Real.log (x / Λ)) =ᶠ[𝓝 μ]
          fun _ => 1 / g₀ ^ 2 := by
        filter_upwards [Ioi_mem_nhds hμ] with x hx
        rw [hMatch x hx]; ring
      have hZero := (hH μ hμ).congr_of_eventuallyEq hEq.symm
      have hU := hZero.unique (hasDerivAt_const μ (1 / g₀ ^ 2))
      have hgμ := hPos μ hμ
      field_simp at hU
      rw [eq_div_iff (by positivity)]
      linarith
  · rintro ⟨hInit, hBeta⟩ μ hμ
    have hZero : ∀ x, 0 < x → HasDerivAt
        (fun x => 1 / g x ^ 2 - b₀ / (8 * π ^ 2) * Real.log (x / Λ)) 0 x := by
      intro x hx
      convert hH x hx using 1
      have hgx := hPos x hx
      have hb := hBeta x hx
      have hg' : g' x = -b₀ * g x ^ 3 / (16 * π ^ 2) / x := by
        rw [eq_div_iff hx.ne', mul_comm]; exact hb
      rw [hg']
      field_simp
      ring
    have hConst : ∀ x y, 0 < x → x < y →
        1 / g x ^ 2 - b₀ / (8 * π ^ 2) * Real.log (x / Λ) =
          1 / g y ^ 2 - b₀ / (8 * π ^ 2) * Real.log (y / Λ) := by
      intro x y hx hxy
      obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope
        (fun x => 1 / g x ^ 2 - b₀ / (8 * π ^ 2) * Real.log (x / Λ)) (fun _ => 0) hxy
        (fun z hz => (hZero z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt)
        (fun z hz => hZero z (lt_trans hx hz.1))
      have hne : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
      rw [eq_comm, div_eq_zero_iff] at hcEq
      rcases hcEq with h | h
      · linarith
      · exact absurd h hne
    have hAtΛ : 1 / g Λ ^ 2 - b₀ / (8 * π ^ 2) * Real.log (Λ / Λ) = 1 / g₀ ^ 2 := by
      rw [hInit, div_self hΛ.ne', Real.log_one]; ring
    rcases lt_trichotomy μ Λ with hlt | heq | hgt
    · have := hConst μ Λ hμ hlt
      linarith
    · subst heq
      linarith
    · have := hConst Λ μ hΛ hgt
      linarith

/-- Each two-plane summand is the product of two Landau-plane heat traces per area (PP-10
  degeneracy and Landau levels in each plane) and the spin factor. -/
theorem twoPlane_component_spectral {e B₁ B₂ L₁ L₂ L₃ L₄ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hL₃ : 0 < L₃) (hL₄ : 0 < L₄) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : e * B₁ * L₁ * L₂ = 2 * π * N₁) (hFlux₂ : e * B₂ * L₃ * L₄ = 2 * π * N₂)
    (hField₁ : 0 < e * B₁) (hField₂ : 0 < e * B₂) (eSpin s : ℝ) (hs : 0 < s) :
    planeFactor (e * B₁) s / (4 * π * s) * (planeFactor (e * B₂) s / (4 * π * s)) *
        Real.exp (s * eSpin) =
      ((landauGuidingCentres e B₁ L₁ L₂).ncard : ℝ) / (L₁ * L₂) * landauLevelSum (e * B₁) s *
        (((landauGuidingCentres e B₂ L₃ L₄).ncard : ℝ) / (L₃ * L₄) * landauLevelSum (e * B₂) s) *
        Real.exp (s * eSpin) := by
  rw [landau_plane_heat_trace hL₁ hL₂ N₁ hN₁ hFlux₁ hField₁ s hs,
    landau_plane_heat_trace hL₃ hL₄ N₂ hN₂ hFlux₂ hField₂ s hs]

/-- The matching definition of `YangMillsOneLoopHeatKernel` is the renormalisation condition of
  `matching_iff_beta` with `b₀ = 2C`. -/
theorem effectiveInvCouplingSq_eq_matching (g₀ Λ C μ : ℝ) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    effectiveInvCouplingSq g₀ Λ C μ = 1 / g₀ ^ 2 + 2 * C / (8 * π ^ 2) * Real.log (μ / Λ) := by
  rw [effectiveInvCouplingSq, properTime_log μ Λ hμ hΛ, Real.log_div (by positivity)
    (by positivity), Real.log_div hμ.ne' hΛ.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

section CartanReduction

open Matrix Function

/-- Joint eigenbasis: a commuting family of symmetric operators on a finite-dimensional complex
  inner-product space has an orthonormal basis of joint eigenvectors. -/
theorem exists_joint_eigenbasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} (T : ι → E →ₗ[ℂ] E) (hSymm : ∀ i, (T i).IsSymmetric)
    (hComm : Pairwise (Commute on T)) :
    ∃ v : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ k i, ∃ c : ℂ, T i (v k) = c • v k := by
  classical
  set V : (ι → ℂ) → Submodule ℂ E := fun α => ⨅ j, Module.End.eigenspace (T j) (α j)
  have hInt0 : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hSymm hComm
  have hOrth0 : OrthogonalFamily ℂ (fun α => V α) fun α => (V α).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hSymm
  let _inst : Fintype {α // V α ≠ ⊥} := hOrth0.independent.fintypeNeBotOfFiniteDimensional
  have hInt : DirectSum.IsInternal fun α : {α // V α ≠ ⊥} => V α :=
    DirectSum.isInternal_ne_bot_iff.mpr hInt0
  have hOrth : OrthogonalFamily ℂ (fun α : {α // V α ≠ ⊥} => V α)
      fun α => (V α).subtypeₗᵢ := hOrth0.comp Subtype.val_injective
  refine ⟨hInt.subordinateOrthonormalBasis rfl hOrth, fun k i => ?_⟩
  have hMem := hInt.subordinateOrthonormalBasis_subordinate rfl k hOrth
  refine ⟨(hInt.subordinateOrthonormalBasisIndex rfl k hOrth).1 i, ?_⟩
  have hi := (Submodule.mem_iInf _).mp hMem i
  exact Module.End.mem_eigenspace_iff.mp hi

/-- **Simultaneous unitary diagonalisation** of a commuting family of Hermitian matrices. -/
theorem exists_unitary_simultaneous_diag {N : Type*} [Fintype N] [DecidableEq N] {ι : Type*}
    (A : ι → Matrix N N ℂ) (hHerm : ∀ i, (A i).IsHermitian)
    (hComm : ∀ i j, Commute (A i) (A j)) :
    ∃ U : Matrix N N ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ i, ∃ d : N → ℂ, star U * A i * U = diagonal d := by
  classical
  set T : ι → EuclideanSpace ℂ N →ₗ[ℂ] EuclideanSpace ℂ N := fun i => Matrix.toEuclideanLin (A i)
  have hSymm : ∀ i, (T i).IsSymmetric := fun i => isSymmetric_toEuclideanLin_iff.mpr (hHerm i)
  have hC : Pairwise (Commute on T) := by
    intro i j _
    show T i * T j = T j * T i
    simp only [T, Module.End.mul_eq_comp, ← toLpLin_mul_same, (hComm i j).eq]
  obtain ⟨v, hv⟩ := exists_joint_eigenbasis T hSymm hC
  set e : Fin (Module.finrank ℂ (EuclideanSpace ℂ N)) ≃ N :=
    (finCongr finrank_euclideanSpace).trans (Fintype.equivFin N).symm
  set w := v.reindex e
  have hw : ∀ l i, ∃ c : ℂ, T i (w l) = c • w l := fun l i => by
    simpa [w, OrthonormalBasis.reindex_apply] using hv (e.symm l) i
  choose d hd using hw
  set U : Matrix N N ℂ := (EuclideanSpace.basisFun N ℂ).toBasis.toMatrix w.toBasis
  have hU : U ∈ unitaryGroup N ℂ :=
    (EuclideanSpace.basisFun N ℂ).toMatrix_orthonormalBasis_mem_unitary w
  have hUapp : ∀ m l, U m l = (w l) m := fun m l => by
    simp [U, Module.Basis.toMatrix_apply]
  refine ⟨U, (mem_unitaryGroup_iff').mp hU, (mem_unitaryGroup_iff).mp hU, fun i => ⟨fun l => d l i, ?_⟩⟩
  have hMul : A i * U = U * diagonal (fun l => d l i) := by
    ext r l
    have h := congrArg (fun x : EuclideanSpace ℂ N => x r) (hd l i)
    simp only [T, toLpLin_apply, PiLp.smul_apply, smul_eq_mul] at h
    rw [mul_diagonal, hUapp, Matrix.mul_apply]
    simp only [hUapp]
    simp only [mulVec, dotProduct] at h
    rw [h, mul_comm]
  rw [Matrix.mul_assoc, hMul, ← Matrix.mul_assoc, (mem_unitaryGroup_iff').mp hU, Matrix.one_mul]

/-- The Seeley–DeWitt density is invariant under a unitary change of colour/spin frame. -/
theorem seeleyDeWittA2_unitary_conj {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ)
    (hU' : U * star U = 1) (Ω : Fin 4 → Fin 4 → Matrix N N ℂ)
    (E : Matrix N N ℂ) :
    seeleyDeWittA2 (fun μ ν => star U * Ω μ ν * U) (star U * E * U) = seeleyDeWittA2 Ω E := by
  have hTr : ∀ X : Matrix N N ℂ, trace (star U * X * U * (star U * X * U)) = trace (X * X) := by
    intro X
    have h1 : star U * X * U * (star U * X * U) = star U * (X * X) * U := by
      calc star U * X * U * (star U * X * U) = star U * X * (U * star U) * X * U := by
              simp only [Matrix.mul_assoc]
        _ = star U * (X * X) * U := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  simp only [seeleyDeWittA2, hTr]

/-- A covariantly constant curvature has commuting components: if `D_ρ Ω_μν = 0` and
  `[D_ρ, D_σ] = ad Ω_ρσ`, then `[Ω_ρσ, Ω_μν] = 0`. -/
theorem covariantlyConstant_commute {N : Type*} [Fintype N] [DecidableEq N]
    (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (Ω : Fin 4 → Fin 4 → Matrix N N ℂ)
    (hCurv : ∀ μ ν x, D μ (D ν x) - D ν (D μ x) = Ω μ ν * x - x * Ω μ ν)
    (hConst : ∀ ρ μ ν, D ρ (Ω μ ν) = 0) (ρ σ μ ν : Fin 4) :
    Commute (Ω ρ σ) (Ω μ ν) := by
  have h := hCurv ρ σ (Ω μ ν)
  rw [hConst, hConst, map_zero, map_zero, sub_zero] at h
  exact (sub_eq_zero.mp h.symm)

/-- The Seeley–DeWitt density of a diagonal (Cartan) background, sector by sector. -/
theorem seeleyDeWittA2_diagonal {N : Type*} [Fintype N] [DecidableEq N]
    (f : Fin 4 → Fin 4 → N → ℂ) (eps : N → ℂ) :
    seeleyDeWittA2 (fun μ ν => diagonal (f μ ν)) (diagonal eps) =
      ∑ j, (1 / 12 * ∑ μ, ∑ ν, f μ ν j ^ 2 + 1 / 2 * eps j ^ 2) := by
  simp only [seeleyDeWittA2, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_four,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Reduction of a covariantly constant background to Cartan charge sectors.** If the
  curvature components are skew-Hermitian and commute with each other and with the Hermitian
  endomorphism `E`, one unitary frame diagonalises all of them, and the Seeley–DeWitt density
  equals that of the resulting diagonal (abelian, sector-by-sector) background. -/
theorem covariantlyConstant_cartan_reduction {N : Type*} [Fintype N] [DecidableEq N]
    (Ω : Fin 4 → Fin 4 → Matrix N N ℂ) (E : Matrix N N ℂ)
    (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν) (hEHerm : E.IsHermitian)
    (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ)) (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ U : Matrix N N ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      ∃ f : Fin 4 → Fin 4 → N → ℂ, ∃ eps : N → ℂ,
        (∀ μ ν, star U * Ω μ ν * U = diagonal (f μ ν)) ∧ star U * E * U = diagonal eps ∧
        seeleyDeWittA2 Ω E = seeleyDeWittA2 (fun μ ν => diagonal (f μ ν)) (diagonal eps) := by
  classical
  set A : Option (Fin 4 × Fin 4) → Matrix N N ℂ := fun o =>
    match o with
    | none => E
    | some p => Complex.I • Ω p.1 p.2
  have hHerm : ∀ o, (A o).IsHermitian := by
    intro o
    cases o with
    | none => exact hEHerm
    | some p =>
      show (Complex.I • Ω p.1 p.2)ᴴ = Complex.I • Ω p.1 p.2
      rw [conjTranspose_smul, hSkew, smul_neg, ← neg_smul]
      congr 1
  have hC : ∀ o o', Commute (A o) (A o') := by
    intro o o'
    cases o with
    | none =>
      cases o' with
      | none => exact Commute.refl _
      | some q => exact (hCommE q.1 q.2).smul_right Complex.I
    | some p =>
      cases o' with
      | none => exact ((hCommE p.1 p.2).symm).smul_left Complex.I
      | some q => exact ((hComm p.1 p.2 q.1 q.2).smul_left Complex.I).smul_right Complex.I
  obtain ⟨U, hU, hU', hDiag⟩ := exists_unitary_simultaneous_diag A hHerm hC
  choose d hd using hDiag
  refine ⟨U, hU, hU', fun μ ν j => -Complex.I * d (some (μ, ν)) j, d none, ?_, hd none, ?_⟩
  · intro μ ν
    have h := hd (some (μ, ν))
    have hΩ : Ω μ ν = (-Complex.I) • A (some (μ, ν)) := by
      show Ω μ ν = (-Complex.I) • (Complex.I • Ω μ ν)
      rw [smul_smul]
      simp
    rw [hΩ, Matrix.mul_smul, Matrix.smul_mul, h]
    ext a c
    simp [diagonal_apply]
  · rw [← seeleyDeWittA2_unitary_conj U hU' Ω E]
    congr 1
    · funext μ ν
      have h := hd (some (μ, ν))
      have hΩ : Ω μ ν = (-Complex.I) • A (some (μ, ν)) := by
        show Ω μ ν = (-Complex.I) • (Complex.I • Ω μ ν)
        rw [smul_smul]
        simp
      rw [hΩ, Matrix.mul_smul, Matrix.smul_mul, h]
      ext a c
      simp [diagonal_apply]
    · exact hd none

end CartanReduction


/-! ## Mode-by-mode form of the regularised action -/

/-- Eigenvalue of `Δ = -D² - E` on the torus mode `(n, m₃, m₄)` of one sector: Landau level `n`
  in the field `b`, free momenta `2πm/L` in the other plane, spin coupling `e`. -/
noncomputable def torusEigenvalue (b e L : ℝ) (x : ℕ × ℤ × ℤ) : ℝ :=
  (2 * x.1 + 1) * b + (2 * π * x.2.1 / L) ^ 2 + (2 * π * x.2.2 / L) ^ 2 - e

/-- Proper-time-regularised one-mode weight `-½ ∫_ε^T ds/s e^{-sλ}`. -/
noncomputable def modeWeight (lam ε T : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in ε..T, s⁻¹ * Real.exp (-(s * lam))

private lemma hasSum_landau (b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    HasSum (fun n : ℕ => Real.exp (-(s * ((2 * n + 1) * b)))) (landauLevelSum b s) := by
  have hr0 : 0 ≤ Real.exp (-(2 * s * b)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * s * b)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hSum : Summable fun n : ℕ => Real.exp (-(s * ((2 * n + 1) * b))) := by
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-(s * b)))).congr
      fun n => ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  exact hSum.hasSum

private lemma hasSum_circle (L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    HasSum (fun m : ℤ => Real.exp (-(s * (2 * π * m / L) ^ 2))) (L * circleHeatTrace L s) := by
  have ht : 0 < 4 * π * s / L ^ 2 := by positivity
  have hSum : Summable fun m : ℤ => Real.exp (-(s * (2 * π * m / L) ^ 2)) := by
    refine (summable_theta_bound _ ht).congr fun m => ?_
    congr 1
    field_simp
    ring
  rw [circleHeatTrace, ← mul_assoc, mul_one_div_cancel hL.ne', one_mul]
  exact hSum.hasSum

private lemma summable_prod_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} (hf : Summable f)
    (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    Summable fun x : ι × κ => f x.1 * g x.2 := by
  refine summable_mul_of_summable_norm ?_ ?_
  · exact hf.congr fun i => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 i)]
  · exact hg.congr fun j => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 j)]

/-- The heat-trace density of one sector is the sum of `e^{-sλ}` over all torus modes. -/
theorem hasSum_sector_modes (b e L s : ℝ) (hb : 0 < b) (hL : 0 < L) (hs : 0 < s) :
    HasSum (fun x : ℕ × ℤ × ℤ => Real.exp (-(s * torusEigenvalue b e L x)))
      (landauLevelSum b s * (L * circleHeatTrace L s) ^ 2 * Real.exp (s * e)) := by
  set f1 : ℕ → ℝ := fun n => Real.exp (-(s * ((2 * n + 1) * b))) with hf1
  set f2 : ℤ → ℝ := fun m => Real.exp (-(s * (2 * π * m / L) ^ 2)) with hf2
  have h1 : HasSum f1 (landauLevelSum b s) := hasSum_landau b s hb hs
  have h2 : HasSum f2 (L * circleHeatTrace L s) := hasSum_circle L s hL hs
  have h22 : HasSum (fun y : ℤ × ℤ => f2 y.1 * f2 y.2)
      (L * circleHeatTrace L s * (L * circleHeatTrace L s)) :=
    h2.mul h2 (summable_prod_nonneg (f := f2) (g := f2) h2.summable h2.summable
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))
  have h3 : HasSum (fun x : ℕ × ℤ × ℤ => f1 x.1 * (f2 x.2.1 * f2 x.2.2))
      (landauLevelSum b s * (L * circleHeatTrace L s * (L * circleHeatTrace L s))) :=
    h1.mul h22 (summable_prod_nonneg (f := f1) (g := fun y : ℤ × ℤ => f2 y.1 * f2 y.2)
      h1.summable h22.summable (fun _ => (Real.exp_pos _).le)
      (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have h4 := h3.mul_right (Real.exp (s * e))
  convert h4 using 1
  · funext x
    simp only [torusEigenvalue, hf1, hf2]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · ring

/-- The mode-sum heat trace as an explicit sum over sectors and torus modes, with weight
  `b/(2πL²)` per mode (the Landau degeneracy per area over the torus area). -/
theorem hasSum_modeHeatTrace {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L s : ℝ}
    (hL : 0 < L) (hs : 0 < s) :
    HasSum (fun x : ℕ × ℤ × ℤ =>
        ∑ j, b j / (2 * π * L ^ 2) * Real.exp (-(s * torusEigenvalue (b j) (e j) L x)))
      (modeHeatTrace b e L s) := by
  unfold modeHeatTrace
  refine hasSum_sum fun j _ => ?_
  have h := (hasSum_sector_modes (b j) (e j) L s (hb j) hL hs).mul_left (b j / (2 * π * L ^ 2))
  convert h using 1
  rw [landauLevelSum_eq _ _ (hb j) hs, planeFactor]
  simp only [(hb j).ne', ↓reduceIte]
  have hsh : 0 < Real.sinh (s * b j) := Real.sinh_pos_iff.mpr (mul_pos hs (hb j))
  field_simp
  ring

/-- **Sum–integral exchange.** The proper-time-regularised action of the mode sum is the sum over
  all torus modes (and sectors) of the per-mode weights `-½ ∫ ds/s e^{-sλ}`, weighted by the
  Landau degeneracy per area over the torus area. -/
theorem modeAction_eq_sum_modeWeights {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    HasSum (fun x : ℕ × ℤ × ℤ =>
        ∑ j, b j / (2 * π * L ^ 2) *
          modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      (modeAction b e L Λ μ) := by
  set a : ℝ := 1 / Λ ^ 2
  set c : ℝ := 1 / μ ^ 2
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  set F : ℕ × ℤ × ℤ → ℝ → ℝ := fun x s =>
    s⁻¹ * ∑ j, b j / (2 * π * L ^ 2) * Real.exp (-(s * torusEigenvalue (b j) (e j) L x))
  have hPos : ∀ s ∈ Set.uIoc a c, 0 < s := by
    intro s hs
    rw [Set.uIoc, Set.mem_Ioc] at hs
    exact lt_of_le_of_lt (le_min ha.le hc.le) hs.1
  have hFcont : ∀ x, ContinuousOn (F x) (Set.uIcc a c) := by
    intro x
    refine (continuousOn_inv₀.mono fun s hs => (uIcc_subset_Ioi ha hc hs).ne').mul ?_
    refine continuousOn_finsetSum _ fun j _ => (continuous_const.mul ?_).continuousOn
    exact Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)
  have hF0 : ∀ x s, 0 < s → 0 ≤ F x s := fun x s hs => by
    simp only [F]
    refine mul_nonneg (inv_nonneg.mpr hs.le) (Finset.sum_nonneg fun j _ => ?_)
    have := hb j
    positivity
  have hLimPt : ∀ s, 0 < s → HasSum (fun x => F x s) (s⁻¹ * modeHeatTrace b e L s) :=
    fun s hs => (hasSum_modeHeatTrace b e hb hL hs).mul_left s⁻¹
  have hInt := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := a) (b := c) (F := F)
    (f := fun s => s⁻¹ * modeHeatTrace b e L s) F
    (fun x => ((hFcont x).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (fun x => MeasureTheory.ae_of_all _ fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x s (hPos s hs))])
    (MeasureTheory.ae_of_all _ fun s hs => (hLimPt s (hPos s hs)).summable) ?_
    (MeasureTheory.ae_of_all _ fun s hs => hLimPt s (hPos s hs))
  · have h := hInt.mul_left (-(1 / 2))
    convert h using 1
    swap
    · rfl
    funext x
    have hFx : (fun t => -(1 / 2) * F x t) = fun t => ∑ j, b j / (2 * π * L ^ 2) * (-(1 / 2)) *
        (t⁻¹ * Real.exp (-(t * torusEigenvalue (b j) (e j) L x))) := by
      funext t
      simp only [F, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← intervalIntegral.integral_const_mul, hFx, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, modeWeight]
      ring
    · intro j _
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul ((continuousOn_inv₀.mono
        fun s hs => (uIcc_subset_Ioi ha hc hs).ne').mul ?_)
      exact (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).continuousOn
  · -- the total is the (continuous) mode-sum integrand
    have hC : ContinuousOn (fun s => thetaSum (L ^ 2 / (4 * π * s)) ^ 2 *
        (s⁻¹ * constantBackgroundHeatTrace b e s)) (Set.uIcc a c) :=
      ((theta_factor_continuousOn hL ha hc).pow 2).mul
        ((continuousOn_inv₀.mono fun s hs => (uIcc_subset_Ioi ha hc hs).ne').mul
          ((constantBackgroundHeatTrace_continuousOn b e).mono (uIcc_subset_Ioi ha hc)))
    refine (hC.intervalIntegrable).congr ?_
    intro s hs
    have hs0 := hPos s hs
    dsimp only
    rw [(hLimPt s hs0).tsum_eq, modeHeatTrace_eq b e hL hs0]
    ring

/-- The per-mode weight is the regularised `½ log λ` of a bosonic Gaussian mode: relative to a
  reference eigenvalue `1`, `w(λ) - w(1) → ½ log λ` as the cut-offs are removed (Frullani). -/
theorem modeWeight_sub_tendsto (lam : ℝ) (hLam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ => modeWeight lam p.1 p.2 - modeWeight 1 p.1 p.2)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (1 / 2 * Real.log lam)) := by
  have h := (properTime_log_eigenvalue lam hLam).const_mul (1 / 2)
  refine h.congr' ?_
  have hEv : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, 0 < p.1 ∧ 0 < p.2 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, 0 < p.1 :=
      tendsto_fst.eventually self_mem_nhdsWithin
    have h2 : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, 0 < p.2 :=
      tendsto_snd.eventually (eventually_gt_atTop 0)
    exact h1.and h2
  filter_upwards [hEv] with p hp
  have hCont : ∀ l : ℝ, ContinuousOn (fun s : ℝ => s⁻¹ * Real.exp (-(s * l))) (Set.uIcc p.1 p.2) :=
    fun l => (continuousOn_inv₀.mono fun s hs => (uIcc_subset_Ioi hp.1 hp.2 hs).ne').mul
      (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).continuousOn
  simp only [modeWeight]
  rw [← mul_sub, ← intervalIntegral.integral_sub (hCont lam).intervalIntegrable
    (hCont 1).intervalIntegrable, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  simp only [mul_one]
  ring

end Coelestis.ParticlePhysics
