import Mathlib
import Coelestis.ContinuumMechanics.RayleighBenard
import Coelestis.ContinuumMechanics.RayleighBenardSineModes
import Coelestis.ContinuumMechanics.RayleighBenardSineProjection

/-!
# FL-20 · Decay of every sine mode of the initial-value problem below onset

FL-48 proves the onset criterion for normal modes `e^{σt}`. This module treats the
time-dependent (initial-value) linear problem for one horizontal wavenumber `k > 0`.

Setting. After horizontal Fourier separation and elimination of the pressure, the linearized
Boussinesq equations between stress-free isothermal plates `z = 0, 1` are, with
`L = d²/dz² − k²` (`rayleighBenardVertical k`),
* momentum: `∂ₜ(L w) = Pr L²w − Pr Ra k² θ`,
* heat: `∂ₜθ = Lθ + w`,
for `t > 0` and `0 ≤ z ≤ 1`, with `w = Lw = θ = 0` on both plates (equivalently
`w = w'' = θ = 0`). These are the time-dependent forms of the FL-48 mode equations
(`σ ↦ ∂ₜ`). The fields are given for all real `t` (values for `t < 0` play no role; extend by
the initial data). Assumptions, all explicit: `w(t)`, `Lw(t)`, `θ(t)` are `C²` in `z`;
`Lw` and `θ` are jointly continuous in `(t, z)`; the time derivatives `∂ₜ(Lw)` and `∂ₜθ`
exist for `t > 0` and are jointly continuous on `t > 0`.

Result. For `Pr > 0`, `Ra < 27π⁴/4` and every vertical mode `n ≥ 1`, the sine coefficients
`Wₙ(t) = ∫₀¹ w sin nπz`, `Θₙ(t) = ∫₀¹ θ sin nπz` obey, for some `γ > 0` and `c > 0`,
`Wₙ(t)² + γ Θₙ(t)² ≤ (Wₙ(0)² + γ Θₙ(0)²) e^{−ct}` for `t ≥ 0`; in particular both tend to `0`.

Proof sketch. Differentiate the sine coefficients under the integral (dominated by a bound
of the continuous time derivative on a compact neighbourhood). The FL-20 sine projection,
applied to `w`, `Lw` and `θ`, turns the two equations into the mode system
`Ẏ = −Pr a Y − b Θ`, `Θ̇ = −a Θ − Y` for `Y = −Wₙ`, `a = k² + n²π²`, `b = Pr Ra k²/a`.
The quadratic form `V = Y² + γΘ²` with `γ = b` if `b > 0` and `γ = Pr a² − b` otherwise has
`V̇ = 2(−Pr a Y² − (b + γ) YΘ − γ a Θ²)`, negative definite because `Ra k² < a³`
(FL-40 lower bound `27π⁴/4 ≤ a³/k²`). Then `V̇ ≤ −cV` and `V e^{ct}` is antitone.

Not covered: the decay rate uniform in `n` and the sum over modes (an `L²` decay statement
needs Parseval for the sine series), rigid plates, the sum over horizontal wavenumbers,
existence of solutions, nonlinear stability.

Catalogue: FL-20 (initial-value problem, mode-wise). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! Sine-coefficient and Lyapunov lemmas shared with RayleighBenardFieldDecay. -/

theorem sine_project_vertical (n : ℕ) (k : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    rayleighSineCoefficient n (rayleighBenardVertical k u) =
      -(k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) * rayleighSineCoefficient n u := by
  have hD : ContDiff ℝ 1 (deriv u) :=
    contDiff_iff_contDiffAt.mpr fun z => hu.contDiffAt.derivWithin (by norm_num)
  have hD₂ : Continuous (deriv (deriv u)) := hD.continuous_deriv_one
  have hp := rayleigh_sine_project_second_derivative n u (deriv u) (deriv (deriv u))
    (fun z => (hu.differentiable (by norm_num) z).hasDerivAt)
    (fun z => (hD.differentiable (by norm_num) z).hasDerivAt) hD₂ h₀ h₁
  have hsin : Continuous (fun z : ℝ => Real.sin (n * Real.pi * z)) := by fun_prop
  have hi := (hD₂.fun_mul hsin).intervalIntegrable (μ := volume) 0 1
  have hj := ((hu.continuous.fun_mul hsin).const_mul (k ^ 2)).intervalIntegrable (μ := volume) 0 1
  change rayleighSineCoefficient n (deriv (deriv u)) = _ at hp
  unfold rayleighSineCoefficient rayleighBenardVertical
  simp only [sub_mul, mul_assoc (k ^ 2)]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul]
  change rayleighSineCoefficient n (deriv (deriv u)) - k ^ 2 * rayleighSineCoefficient n u = _
  rw [hp]
  unfold rayleighSineCoefficient
  ring

theorem continuous_vertical (k : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) :
    Continuous (rayleighBenardVertical k u) := by
  have hD : ContDiff ℝ 1 (deriv u) :=
    contDiff_iff_contDiffAt.mpr fun z => hu.contDiffAt.derivWithin (by norm_num)
  unfold rayleighBenardVertical
  exact hD.continuous_deriv_one.sub (continuous_const.mul hu.continuous)

/-- Sine coefficients of functions that agree on the layer agree. -/
theorem sineCoefficient_congr (n : ℕ) (f g : ℝ → ℝ) (h : ∀ z ∈ Icc (0 : ℝ) 1, f z = g z) :
    rayleighSineCoefficient n f = rayleighSineCoefficient n g := by
  unfold rayleighSineCoefficient
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  simp only [h z hz]

/-- Linearity of the sine coefficient. -/
theorem sineCoefficient_linear (n : ℕ) (α β : ℝ) (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : Continuous g) :
    rayleighSineCoefficient n (fun z => α * f z + β * g z) =
      α * rayleighSineCoefficient n f + β * rayleighSineCoefficient n g := by
  have hsin : Continuous (fun z : ℝ => Real.sin (n * Real.pi * z)) := by fun_prop
  have i1 : IntervalIntegrable (fun z => α * (f z * Real.sin (n * Real.pi * z))) volume 0 1 :=
    (by fun_prop : Continuous fun z => α * (f z * Real.sin (n * Real.pi * z))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => β * (g z * Real.sin (n * Real.pi * z))) volume 0 1 :=
    (by fun_prop : Continuous fun z => β * (g z * Real.sin (n * Real.pi * z))).intervalIntegrable _ _
  unfold rayleighSineCoefficient
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 i2]
  congr 1
  funext z
  ring

/-- Continuity in time of a sine coefficient of a jointly continuous field. -/
theorem continuous_sineCoefficient (n : ℕ) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun t => rayleighSineCoefficient n (F t)) := by
  unfold rayleighSineCoefficient
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t z => F t z * Real.sin (n * Real.pi * z))
  change Continuous (fun p : ℝ × ℝ => F p.1 p.2 * Real.sin (n * Real.pi * p.2))
  fun_prop

/-- Differentiation of a sine coefficient under the integral. -/
theorem hasDerivAt_sineCoefficient (n : ℕ) (F F' : ℝ → ℝ → ℝ) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hF : ∀ t, Continuous (F t))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Ioi 0 ×ˢ univ))
    (hD : ∀ t > 0, ∀ z, HasDerivAt (fun s => F s z) (F' t z) t) :
    HasDerivAt (fun t => rayleighSineCoefficient n (F t)) (rayleighSineCoefficient n (F' t₀)) t₀ := by
  set K : Set (ℝ × ℝ) := Icc (t₀ / 2) (2 * t₀) ×ˢ Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKsub : K ⊆ Ioi 0 ×ˢ univ := by
    intro p hp
    exact ⟨show (0 : ℝ) < p.1 by linarith [hp.1.1], trivial⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hF'.mono hKsub)
  have hsin : Continuous (fun z : ℝ => Real.sin (n * Real.pi * z)) := by fun_prop
  have hF't₀ : Continuous (F' t₀) := by
    have := hF'.comp_continuous (Continuous.prodMk continuous_const continuous_id)
      (fun z => show ((t₀, z) : ℝ × ℝ) ∈ Ioi 0 ×ˢ univ from ⟨ht₀, trivial⟩)
    exact this
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun t z => F t z * Real.sin (n * Real.pi * z))
    (F' := fun t z => F' t z * Real.sin (n * Real.pi * z)) (x₀ := t₀)
    (s := Ioo (t₀ / 2) (2 * t₀)) (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => ((hF t).mul hsin).aestronglyMeasurable)
    (((hF t₀).mul hsin).intervalIntegrable _ _)
    ((hF't₀.mul hsin).aestronglyMeasurable)
    (Eventually.of_forall fun z hz x hx => by
      have hz' : z ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hz; exact ⟨hz.1.le, hz.2⟩
      have hb := hM (x, z) ⟨⟨hx.1.le, hx.2.le⟩, hz'⟩
      rw [norm_mul]
      calc ‖F' x z‖ * ‖Real.sin (n * Real.pi * z)‖ ≤ M * 1 := by
            apply mul_le_mul hb (by simpa using Real.abs_sin_le_one _) (norm_nonneg _)
            exact (norm_nonneg _).trans hb
        _ = M := mul_one M)
    intervalIntegrable_const
    (Eventually.of_forall fun z _ x hx =>
      (hD x (by linarith [hx.1]) z).mul_const _)
  exact hres.2

/-- A negative definite quadratic form dominates a weighted sum of squares. -/
theorem quadratic_negDef (p q r γ : ℝ) (hp : 0 < p) (hr : 0 < r) (hγ : 0 < γ)
    (hq : q ^ 2 < 4 * p * r) :
    ∃ μ > 0, ∀ x y : ℝ, -p * x ^ 2 + q * x * y - r * y ^ 2 ≤ -μ * (x ^ 2 + γ * y ^ 2) := by
  set ε := (4 * p * r - q ^ 2) / (8 * p * r) with hε
  have hpr : 0 < 8 * p * r := by positivity
  have hε0 : 0 < ε := div_pos (by linarith) hpr
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_iff₀ hpr]; nlinarith [sq_nonneg q]
  have hdisc : q ^ 2 ≤ 4 * (1 - ε) ^ 2 * p * r := by
    have h2 : 4 * p * r * (1 - 2 * ε) = q ^ 2 := by
      rw [hε]; field_simp; ring
    nlinarith [sq_nonneg ε, mul_pos hp hr]
  set m := min p (r / γ) with hm
  have hm0 : 0 < m := lt_min hp (div_pos hr hγ)
  refine ⟨ε * m, mul_pos hε0 hm0, fun x y => ?_⟩
  have hstep : -p * x ^ 2 + q * x * y - r * y ^ 2 ≤ -ε * (p * x ^ 2 + r * y ^ 2) := by
    have hc : 0 < 4 * (1 - ε) * p := by
      have : 0 < 1 - ε := by linarith
      positivity
    have key : 0 ≤ (2 * (1 - ε) * p * x - q * y) ^ 2 +
        (4 * (1 - ε) ^ 2 * p * r - q ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    have hid : (2 * (1 - ε) * p * x - q * y) ^ 2 + (4 * (1 - ε) ^ 2 * p * r - q ^ 2) * y ^ 2 =
        4 * (1 - ε) * p * ((1 - ε) * p * x ^ 2 - q * x * y + (1 - ε) * r * y ^ 2) := by ring
    rw [hid] at key
    have : 0 ≤ (1 - ε) * p * x ^ 2 - q * x * y + (1 - ε) * r * y ^ 2 := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hc hneg
      linarith
    linarith
  have hsum : m * (x ^ 2 + γ * y ^ 2) ≤ p * x ^ 2 + r * y ^ 2 := by
    have h1 : m ≤ p := min_le_left _ _
    have h2 : m ≤ r / γ := min_le_right _ _
    have h2' : m * γ ≤ r := by rwa [le_div_iff₀ hγ] at h2
    nlinarith [sq_nonneg x, sq_nonneg y]
  nlinarith [hsum, hε0]

/-- Exponential decay from a differential inequality `V' ≤ -μ V` on `t > 0`. -/
theorem decay_of_deriv_le (V V' : ℝ → ℝ) (μ : ℝ) (hV : Continuous V)
    (hD : ∀ t > 0, HasDerivAt V (V' t) t) (hle : ∀ t > 0, V' t ≤ -μ * V t) :
    ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-μ * t) := by
  set g : ℝ → ℝ := fun t => V t * Real.exp (μ * t) with hg
  have hgD : ∀ t > 0, HasDerivAt g ((V' t + μ * V t) * Real.exp (μ * t)) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
      simpa using ((hasDerivAt_id t).const_mul μ).exp
    convert (hD t ht).mul he using 1
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (hV.mul (by fun_prop)).continuousOn
    · rw [interior_Ici]
      intro t ht
      exact (hgD t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hgD t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle t ht]) (Real.exp_pos _).le
  intro t ht
  have h := hanti self_mem_Ici ht ht
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at h
  have he : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc V t = V t * Real.exp (μ * t) * Real.exp (-μ * t) := by
        rw [mul_assoc, mul_comm (Real.exp (μ * t)), he, mul_one]
    _ ≤ V 0 * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- **FL-20 · mode-wise decay of the initial-value problem below onset.** For the linearized
free–free Boussinesq problem at horizontal wavenumber `k > 0`, `Pr > 0` and
`Ra < 27π⁴/4`, every vertical sine mode `n ≥ 1` of `w` and `θ` decays exponentially:
`Wₙ(t)² + γ Θₙ(t)² ≤ (Wₙ(0)² + γ Θₙ(0)²) e^{−ct}` for some `γ, c > 0` and all `t ≥ 0`. -/
theorem rayleigh_benard_mode_energy_decay (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ γ > 0, ∃ c > 0, ∀ t ≥ 0,
      rayleighSineCoefficient n (w t) ^ 2 + γ * rayleighSineCoefficient n (θ t) ^ 2 ≤
        (rayleighSineCoefficient n (w 0) ^ 2 + γ * rayleighSineCoefficient n (θ 0) ^ 2) *
          Real.exp (-c * t) := by
  set a : ℝ := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set X : ℝ → ℝ := fun t => rayleighSineCoefficient n (rayleighBenardVertical k (w t)) with hX
  set Θ : ℝ → ℝ := fun t => rayleighSineCoefficient n (θ t) with hΘ
  -- coefficient of `w` from that of `Lw`
  have hW : ∀ t, rayleighSineCoefficient n (w t) = -(X t / a) := by
    intro t
    have h := sine_project_vertical n k (w t) (hw t) (hw₀ t) (hw₁ t)
    simp only [hX]
    rw [h]
    field_simp
    rw [ha]
    ring
  -- the mode system
  have hXD : ∀ t > 0, HasDerivAt X (-(Pr * a) * X t - Pr * Ra * k ^ 2 * Θ t) t := by
    intro t ht
    have hd := hasDerivAt_sineCoefficient n (fun s z => rayleighBenardVertical k (w s) z) wDot t ht
      (fun s => continuous_vertical k (w s) (hw s)) hwDotCont hwDot
    convert hd using 1
    rw [sineCoefficient_congr n (wDot t)
      (fun z => Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z +
        (-(Pr * Ra * k ^ 2)) * θ t z) (fun z hz => by rw [hMomentum t ht z hz]; ring),
      sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (hLw t)) (hθ t).continuous,
      sine_project_vertical n k _ (hLw t) (hLw₀ t) (hLw₁ t)]
    simp only [hX, hΘ, ha]
    ring
  have hΘD : ∀ t > 0, HasDerivAt Θ (-a * Θ t - X t / a) t := by
    intro t ht
    have hd := hasDerivAt_sineCoefficient n θ θDot t ht (fun s => (hθ s).continuous)
      hθDotCont hθDot
    convert hd using 1
    rw [sineCoefficient_congr n (θDot t)
      (fun z => 1 * rayleighBenardVertical k (θ t) z + 1 * w t z)
      (fun z hz => by rw [hHeat t ht z hz]; ring),
      sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (hθ t)) (hw t).continuous,
      sine_project_vertical n k _ (hθ t) (hθ₀ t) (hθ₁ t), hW t]
    simp only [hΘ, ha]
    ring
  -- the stability margin `Ra k² < a³`
  have hmargin : Ra * k ^ 2 < a ^ 3 := by
    have hlow := rayleigh_benard_free_free_neutral_lower_bound hk hn
    have hk2 : 0 < k ^ 2 := by positivity
    have : Ra < a ^ 3 / k ^ 2 := lt_of_lt_of_le hRa hlow
    rwa [lt_div_iff₀ hk2] at this
  set b : ℝ := Pr * Ra * k ^ 2 / a with hb
  have hbc : b < Pr * a ^ 2 := by
    rw [hb, div_lt_iff₀ ha0]
    have : Pr * (Ra * k ^ 2) < Pr * a ^ 3 := mul_lt_mul_of_pos_left hmargin hPr
    nlinarith
  -- the weight
  obtain ⟨γ, hγ, hdisc⟩ : ∃ γ > 0, (b + γ) ^ 2 < 4 * (Pr * a) * (γ * a) := by
    by_cases hbpos : 0 < b
    · refine ⟨b, hbpos, ?_⟩
      have : 4 * (Pr * a) * (b * a) = 4 * b * (Pr * a ^ 2) := by ring
      rw [this]; nlinarith
    · push_neg at hbpos
      have hc : 0 < Pr * a ^ 2 := by positivity
      refine ⟨Pr * a ^ 2 - b, by linarith, ?_⟩
      have : 4 * (Pr * a) * ((Pr * a ^ 2 - b) * a) = 4 * (Pr * a ^ 2) * (Pr * a ^ 2 - b) := by ring
      rw [this]
      nlinarith
  obtain ⟨μ, hμ, hquad⟩ := quadratic_negDef (Pr * a) (-(b + γ)) (γ * a) γ (by positivity)
    (by positivity) hγ (by nlinarith [hdisc])
  -- the Lyapunov function
  set V : ℝ → ℝ := fun t => (X t / a) ^ 2 + γ * Θ t ^ 2 with hV
  have hXc : Continuous X := continuous_sineCoefficient n _ hLwJoint
  have hΘc : Continuous Θ := continuous_sineCoefficient n θ hθJoint
  have hVc : Continuous V := by
    simp only [hV]; exact ((hXc.div_const a).pow 2).add (continuous_const.mul (hΘc.pow 2))
  set V' : ℝ → ℝ := fun t => 2 * (X t / a) * ((-(Pr * a) * X t - Pr * Ra * k ^ 2 * Θ t) / a) +
    γ * (2 * Θ t * (-a * Θ t - X t / a)) with hV'
  have hVD : ∀ t > 0, HasDerivAt V (V' t) t := by
    intro t ht
    have h1 := ((hXD t ht).div_const a).pow 2
    have h2 := ((hΘD t ht).pow 2).const_mul γ
    convert h1.add h2 using 1
    simp only [hV']
    push_cast
    ring
  have hVle : ∀ t > 0, V' t ≤ -(2 * μ) * V t := by
    intro t _
    have hq := hquad (X t / a) (Θ t)
    have hid : V' t = 2 * (-(Pr * a) * (X t / a) ^ 2 + (-(b + γ)) * (X t / a) * Θ t -
        γ * a * Θ t ^ 2) := by
      simp only [hV', hb]
      field_simp
      ring
    rw [hid]
    simp only [hV]
    nlinarith [hq]
  have hdecay := decay_of_deriv_le V V' (2 * μ) hVc hVD hVle
  refine ⟨γ, hγ, 2 * μ, by positivity, fun t ht => ?_⟩
  have h := hdecay t ht
  have hsq : ∀ s, rayleighSineCoefficient n (w s) ^ 2 = (X s / a) ^ 2 := by
    intro s; rw [hW s]; ring
  rw [hsq t, hsq 0]
  exact h

/-- **FL-20 · every sine mode of the initial-value problem decays below onset.** Under the
hypotheses of `rayleigh_benard_mode_energy_decay`, the sine coefficients of `w(t)` and
`θ(t)` tend to `0` as `t → ∞`. -/
theorem rayleigh_benard_mode_tendsto_zero (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z)
    (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun t => rayleighSineCoefficient n (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => rayleighSineCoefficient n (θ t)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, c, hc, hbound⟩ := rayleigh_benard_mode_energy_decay k Pr Ra hk hPr hRa w θ wDot
    θDot hw hLw hθ hw₀ hw₁ hLw₀ hLw₁ hθ₀ hθ₁ hLwJoint hθJoint hwDotCont hθDotCont hwDot hθDot
    hMomentum hHeat n hn
  set E₀ := rayleighSineCoefficient n (w 0) ^ 2 + γ * rayleighSineCoefficient n (θ 0) ^ 2
  have hexp : Tendsto (fun t : ℝ => E₀ * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).inv_tendsto_atTop
    have h' : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
      refine h.congr fun t => ?_
      simp [Function.comp, Real.exp_neg, neg_mul]
    simpa using h'.const_mul E₀
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (E₀ * Real.exp (-c * t))) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hexp
    rw [Real.sqrt_zero] at h0
    exact h0
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsqrt
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have := hbound t ht
    have h1 := mul_nonneg hγ.le (sq_nonneg (rayleighSineCoefficient n (θ t)))
    linarith
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt' : Tendsto (fun t : ℝ => Real.sqrt (E₀ * Real.exp (-c * t) / γ)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto _).comp (hexp.div_const γ)
      rw [zero_div, Real.sqrt_zero] at h0
      exact h0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsqrt'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hγ]
    have := hbound t ht
    have h1 := sq_nonneg (rayleighSineCoefficient n (w t))
    linarith

end Coelestis.ContinuumMechanics
