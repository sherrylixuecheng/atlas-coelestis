import Mathlib

/-!
# Fréedericksz transition: threshold field of a splay cell

**Theory.** A nematic layer of thickness `d` between plates with strong planar anchoring
(director tilt `θ(0) = θ(d) = 0`) is subjected to a field `E` normal to the plates. In the
one-elastic-constant approximation with positive dielectric anisotropy `Δε`, the second
variation of the Frank plus dielectric free energy per unit area about the undistorted state
`θ ≡ 0` is

  `Q_E[θ] = ∫₀^d (K θ′² − ε₀ Δε E² θ²) dz`.

The undistorted state stops being a local minimum at the Fréedericksz threshold
(Fréedericksz and Zolina 1933)

  `E_c = (π/d) √(K/(ε₀ Δε))`.

**Results.**
* `dirichlet_wirtinger`: the sharp Dirichlet Wirtinger (Poincaré) inequality
  `(π/d)² ∫₀^d θ² ≤ ∫₀^d θ′²` for `C¹` functions vanishing at both ends.
* `freedericksz_critical_sq`: `ε₀ Δε E_c² = K (π/d)²`.
* `freedericksz_quadratic_lower_bound`: `Q_E[θ] ≥ (K (π/d)² − ε₀ Δε E²) ∫ θ²`.
* `freedericksz_stable_below`: for `0 ≤ E < E_c`, `Q_E[θ] > 0` for every admissible `θ` that is
  not identically zero on `[0, d]`.
* `freedericksz_marginal_at_threshold`: at `E = E_c`, `Q_E[θ] ≥ 0` for every admissible `θ`,
  with equality for the splay mode `θ = sin(πz/d)`.
* `freedericksz_unstable_above`: for `E > E_c`, `Q_E[sin(πz/d)] < 0`.
* `freedericksz_sine_mode`: `Q_E[sin(πz/d)] = (d/2)(K (π/d)² − ε₀ Δε E²)`;
  `freedericksz_sine_admissible`: the splay mode satisfies the boundary and regularity
  hypotheses.

So the undistorted state is linearly stable iff `E ≤ E_c`, strictly so iff `E < E_c`.

**Setting and assumptions** (explicit hypotheses): `d > 0`, `K > 0`, `ε₀ > 0`, `Δε > 0`,
`E ≥ 0` where the threshold is compared. Admissible perturbations: `θ` with a derivative `θ′`
(`HasDerivAt θ (θ′ z) z` at every `z ∈ [0, d]`, two-sided at the end points), `θ′` continuous on
`[0, d]`, and `θ(0) = θ(d) = 0` (strong anchoring). The quadratic form `Q_E` is the stated
definition of the second variation; its derivation from the full Frank and dielectric energies
(and the neglect of field non-uniformity inside the cell) is not formalized here.

Version: splay geometry, one elastic constant, electric field, linear stability of the
undistorted state.

**Not covered.** The nonlinear post-threshold director profile and its bifurcation; twist and
bend geometries with their own elastic constants; weak anchoring; the magnetic-field form
(same algebra with `χ_a B²/μ₀` in place of `ε₀ Δε E²`, not stated separately); field screening
and flexoelectric effects.

Proof sketch: for `ε > 0` put `μ = π/(d + 2ε)` and `φ(z) = sin(μ(z + ε))`, which is positive on
`[0, d]`. With `ψ = φ′/φ = μ cot(μ(z + ε))`, Picone's identity
`θ′² − μ²θ² = (θ′ − θψ)² + (θ²ψ)′` integrates to `∫ θ′² ≥ μ² ∫ θ²` because `θ²ψ` vanishes at both
ends; letting `ε → 0⁺` gives the sharp constant `(π/d)²`. The stability statements follow by
linearity of the integral; the splay-mode value uses `∫₀^π sin² = ∫₀^π cos² = π/2`.

The sharp Wirtinger step exists upstream in Tau Ceti (`TauCeti.integral_sq_le_of_eq_zero`, gap
audit F §3.6) but is not in the vendored port, so it is proved locally here.

Sources (pending verification): Fréedericksz and Zolina, Trans. Faraday Soc. 29, 919–930 (1933).
Catalogue id: PS-75 (related to PS-15, context PS-39; gap audit F row 82).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Real Filter Topology

/-- Second variation `Q_E[θ] = ∫₀^d (K θ′² − ε₀ Δε E² θ²) dz` of the splay-cell free energy about
the undistorted state, for a tilt perturbation `θ` with derivative `θ′`. -/
noncomputable def freederickszQuadratic (K ε₀ Δε E d : ℝ) (θ θ' : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..d, (K * θ' z ^ 2 - ε₀ * Δε * E ^ 2 * θ z ^ 2)

/-- Fréedericksz threshold field `E_c = (π/d) √(K/(ε₀ Δε))`. -/
noncomputable def freederickszCriticalField (K ε₀ Δε d : ℝ) : ℝ :=
  π / d * Real.sqrt (K / (ε₀ * Δε))

/-- Picone's identity integrated: if `ψ′ = −(μ² + ψ²)` on `[0, d]` and `θ` vanishes at both
ends, then `μ² ∫ θ² ≤ ∫ θ′²`. -/
private lemma picone_integral {d μ : ℝ} (hd : 0 < d) (θ θ' ψ : ℝ → ℝ)
    (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d))
    (hψd : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt ψ (-(μ ^ 2 + ψ z ^ 2)) z)
    (h0 : θ 0 = 0) (hd0 : θ d = 0) :
    μ ^ 2 * (∫ z in (0 : ℝ)..d, θ z ^ 2) ≤ ∫ z in (0 : ℝ)..d, θ' z ^ 2 := by
  have hF : ∀ z ∈ Set.uIcc (0 : ℝ) d, HasDerivAt (fun t => θ t * θ t * ψ t)
      (2 * θ z * θ' z * ψ z - θ z ^ 2 * (μ ^ 2 + ψ z ^ 2)) z := by
    intro z hz
    rw [Set.uIcc_of_le hd.le] at hz
    refine (((hθ z hz).fun_mul (hθ z hz)).fun_mul (hψd z hz)).congr_deriv ?_
    ring
  have hθc : ContinuousOn θ (Set.Icc 0 d) := fun z hz =>
    (hθ z hz).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Set.Icc 0 d) := fun z hz =>
    (hψd z hz).continuousAt.continuousWithinAt
  have hII : ∀ u : ℝ → ℝ, ContinuousOn u (Set.Icc 0 d) →
      IntervalIntegrable u MeasureTheory.volume 0 d := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hd.le]
  have hconst : ∀ c : ℝ, ContinuousOn (fun _ : ℝ => c) (Set.Icc (0 : ℝ) d) :=
    fun c => continuousOn_const
  have hF'int := hII (fun z => 2 * θ z * θ' z * ψ z - θ z ^ 2 * (μ ^ 2 + ψ z ^ 2))
    (((((hconst 2).fun_mul hθc).fun_mul hθ').fun_mul hψc).fun_sub
      ((hθc.fun_pow 2).fun_mul ((hconst (μ ^ 2)).fun_add (hψc.fun_pow 2))))
  have hRint := hII (fun z => θ' z ^ 2 - μ ^ 2 * θ z ^ 2)
    ((hθ'.fun_pow 2).fun_sub ((hconst (μ ^ 2)).fun_mul (hθc.fun_pow 2)))
  have key : ∀ z ∈ Set.Icc (0 : ℝ) d,
      2 * θ z * θ' z * ψ z - θ z ^ 2 * (μ ^ 2 + ψ z ^ 2) ≤ θ' z ^ 2 - μ ^ 2 * θ z ^ 2 :=
    fun z _ => by
      have hsq : θ' z ^ 2 - μ ^ 2 * θ z ^ 2 -
          (2 * θ z * θ' z * ψ z - θ z ^ 2 * (μ ^ 2 + ψ z ^ 2)) = (θ' z - θ z * ψ z) ^ 2 := by
        ring
      rw [← sub_nonneg, hsq]
      exact sq_nonneg _
  have hmono := intervalIntegral.integral_mono_on hd.le hF'int hRint key
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'int,
    intervalIntegral.integral_sub (hII (fun z => θ' z ^ 2) (hθ'.fun_pow 2))
      (hII (fun z => μ ^ 2 * θ z ^ 2) ((hconst (μ ^ 2)).fun_mul (hθc.fun_pow 2))),
    intervalIntegral.integral_const_mul] at hmono
  simp only [h0, hd0, zero_mul, sub_zero] at hmono
  exact sub_nonneg.mp hmono

/-- Picone step: for every `ε > 0`, `(π/(d + 2ε))² ∫ θ² ≤ ∫ θ′²`. -/
private lemma wirtinger_shifted {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (θ θ' : ℝ → ℝ)
    (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0) :
    (π / (d + 2 * ε)) ^ 2 * ∫ z in (0 : ℝ)..d, θ z ^ 2 ≤ ∫ z in (0 : ℝ)..d, θ' z ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = π / (d + 2 * ε) := ⟨_, rfl⟩
  rw [← hμ]
  have hμpos : 0 < μ := by
    rw [hμ]
    exact div_pos Real.pi_pos (by linarith)
  have hs : ∀ z ∈ Set.Icc (0 : ℝ) d, 0 < Real.sin (μ * (z + ε)) := by
    intro z hz
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hμpos (by linarith [hz.1])) ?_
    rw [hμ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < d + 2 * ε)]
    exact mul_lt_mul_of_pos_left (by linarith [hz.2]) Real.pi_pos
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun t => μ * Real.cos (μ * (t + ε)) / Real.sin (μ * (t + ε)) := ⟨_, rfl⟩
  have hψd : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt ψ (-(μ ^ 2 + ψ z ^ 2)) z := by
    intro z hz
    have hsz := (hs z hz).ne'
    have hlin : HasDerivAt (fun t : ℝ => μ * (t + ε)) μ z := by
      simpa using ((hasDerivAt_id' z).add_const ε).const_mul μ
    have hq := (hlin.cos.const_mul μ).fun_div hlin.sin hsz
    rw [hψdef]
    refine hq.congr_deriv ?_
    field_simp
    ring
  exact picone_integral hd θ θ' ψ hθ hθ' hψd h0 hd0

/-- **Sharp Dirichlet Wirtinger inequality.** For `θ` with continuous derivative on `[0, d]` and
`θ(0) = θ(d) = 0`, `(π/d)² ∫₀^d θ² ≤ ∫₀^d θ′²`. -/
theorem dirichlet_wirtinger {d : ℝ} (hd : 0 < d) (θ θ' : ℝ → ℝ)
    (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0) :
    (π / d) ^ 2 * ∫ z in (0 : ℝ)..d, θ z ^ 2 ≤ ∫ z in (0 : ℝ)..d, θ' z ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ z in (0 : ℝ)..d, θ z ^ 2 := ⟨_, rfl⟩
  rw [← hB]
  have hlin : Tendsto (fun ε : ℝ => d + 2 * ε) (𝓝[>] 0) (𝓝 d) := by
    have h : Tendsto (fun ε : ℝ => d + 2 * ε) (𝓝 0) (𝓝 (d + 2 * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ => (π / (d + 2 * ε)) ^ 2 * B) (𝓝[>] 0)
      (𝓝 ((π / d) ^ 2 * B)) :=
    ((tendsto_const_nhds.div hlin hd.ne').pow 2).mul_const B
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  rw [hB]
  exact wirtinger_shifted hd hε θ θ' hθ hθ' h0 hd0

/-- **Threshold identity.** `ε₀ Δε E_c² = K (π/d)²`. -/
theorem freedericksz_critical_sq {d K ε₀ Δε : ℝ} (hd : 0 < d) (hK : 0 < K) (hε₀ : 0 < ε₀)
    (hΔε : 0 < Δε) :
    ε₀ * Δε * freederickszCriticalField K ε₀ Δε d ^ 2 = K * (π / d) ^ 2 := by
  unfold freederickszCriticalField
  rw [mul_pow, Real.sq_sqrt (div_nonneg hK.le (mul_pos hε₀ hΔε).le)]
  have hne : ε₀ * Δε ≠ 0 := (mul_pos hε₀ hΔε).ne'
  have hdne : d ≠ 0 := hd.ne'
  field_simp

/-- `Q_E` splits as `K ∫ θ′² − ε₀ Δε E² ∫ θ²`. -/
private lemma freedericksz_quadratic_eq {d : ℝ} (hd : 0 < d) (K ε₀ Δε E : ℝ) (θ θ' : ℝ → ℝ)
    (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) :
    freederickszQuadratic K ε₀ Δε E d θ θ' =
      K * (∫ z in (0 : ℝ)..d, θ' z ^ 2) - ε₀ * Δε * E ^ 2 * ∫ z in (0 : ℝ)..d, θ z ^ 2 := by
  have hθc : ContinuousOn θ (Set.Icc 0 d) := fun z hz =>
    (hθ z hz).continuousAt.continuousWithinAt
  have hII : ∀ u : ℝ → ℝ, ContinuousOn u (Set.Icc 0 d) →
      IntervalIntegrable u MeasureTheory.volume 0 d := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hd.le]
  unfold freederickszQuadratic
  have hconst : ∀ c : ℝ, ContinuousOn (fun _ : ℝ => c) (Set.Icc (0 : ℝ) d) :=
    fun c => continuousOn_const
  rw [intervalIntegral.integral_sub
      (hII (fun z => K * θ' z ^ 2) ((hconst K).fun_mul (hθ'.fun_pow 2)))
      (hII (fun z => ε₀ * Δε * E ^ 2 * θ z ^ 2)
        ((hconst (ε₀ * Δε * E ^ 2)).fun_mul (hθc.fun_pow 2))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Lower bound.** `Q_E[θ] ≥ (K (π/d)² − ε₀ Δε E²) ∫ θ²` for every admissible `θ`. -/
theorem freedericksz_quadratic_lower_bound {d K ε₀ Δε E : ℝ} (hd : 0 < d) (hK : 0 < K)
    (θ θ' : ℝ → ℝ) (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0) :
    (K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2) * ∫ z in (0 : ℝ)..d, θ z ^ 2 ≤
      freederickszQuadratic K ε₀ Δε E d θ θ' := by
  rw [freedericksz_quadratic_eq hd K ε₀ Δε E θ θ' hθ hθ']
  have hW := mul_le_mul_of_nonneg_left (dirichlet_wirtinger hd θ θ' hθ hθ' h0 hd0) hK.le
  have hsplit : (K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2) * ∫ z in (0 : ℝ)..d, θ z ^ 2 =
      K * ((π / d) ^ 2 * ∫ z in (0 : ℝ)..d, θ z ^ 2) -
        ε₀ * Δε * E ^ 2 * ∫ z in (0 : ℝ)..d, θ z ^ 2 := by ring
  rw [hsplit]
  exact sub_le_sub_right hW _

/-- **Stability below threshold.** For `0 ≤ E < E_c`, every admissible perturbation that is not
identically zero on `[0, d]` raises the energy: `Q_E[θ] > 0`. -/
theorem freedericksz_stable_below {d K ε₀ Δε E : ℝ} (hd : 0 < d) (hK : 0 < K) (hε₀ : 0 < ε₀)
    (hΔε : 0 < Δε) (hE : 0 ≤ E) (hBelow : E < freederickszCriticalField K ε₀ Δε d)
    (θ θ' : ℝ → ℝ) (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0)
    (hNonzero : ∃ z ∈ Set.Icc (0 : ℝ) d, θ z ≠ 0) :
    0 < freederickszQuadratic K ε₀ Δε E d θ θ' := by
  have hlow := freedericksz_quadratic_lower_bound (ε₀ := ε₀) (Δε := Δε) (E := E) hd hK θ θ'
    hθ hθ' h0 hd0
  have hθc : ContinuousOn θ (Set.Icc 0 d) := fun z hz =>
    (hθ z hz).continuousAt.continuousWithinAt
  obtain ⟨z₀, hz₀, hθz₀⟩ := hNonzero
  have hpos : 0 < ∫ z in (0 : ℝ)..d, θ z ^ 2 :=
    intervalIntegral.integral_pos hd (hθc.pow 2) (fun x _ => sq_nonneg (θ x))
      ⟨z₀, hz₀, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hθz₀))⟩
  have hgap : 0 < K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2 := by
    have hc := freedericksz_critical_sq hd hK hε₀ hΔε
    have hsq : E ^ 2 < freederickszCriticalField K ε₀ Δε d ^ 2 := by nlinarith
    have hlt := mul_lt_mul_of_pos_left hsq (mul_pos hε₀ hΔε)
    linarith
  exact lt_of_lt_of_le (mul_pos hgap hpos) hlow

/-- `∫₀^d sin²(πz/d) dz = d/2`. -/
private lemma integral_sin_sq_mode {d : ℝ} (hd : 0 < d) :
    ∫ z in (0 : ℝ)..d, Real.sin (π / d * z) ^ 2 = d / 2 := by
  have hc : π / d ≠ 0 := div_ne_zero Real.pi_ne_zero hd.ne'
  have hπd : π / d * d = π := div_mul_cancel₀ π hd.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc, mul_zero, hπd,
    integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add, smul_eq_mul, inv_div]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hdne : d ≠ 0 := hd.ne'
  field_simp

/-- `∫₀^d cos²(πz/d) dz = d/2`. -/
private lemma integral_cos_sq_mode {d : ℝ} (hd : 0 < d) :
    ∫ z in (0 : ℝ)..d, Real.cos (π / d * z) ^ 2 = d / 2 := by
  have hc : π / d ≠ 0 := div_ne_zero Real.pi_ne_zero hd.ne'
  have hπd : π / d * d = π := div_mul_cancel₀ π hd.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc, mul_zero, hπd,
    integral_cos_sq]
  simp only [Real.sin_zero, Real.sin_pi, mul_zero, sub_zero, zero_add, smul_eq_mul, inv_div]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hdne : d ≠ 0 := hd.ne'
  field_simp

/-- **Splay mode is admissible.** `θ = sin(πz/d)` has derivative `(π/d) cos(πz/d)`, which is
continuous, and vanishes at both plates. -/
theorem freedericksz_sine_admissible {d : ℝ} (hd : 0 < d) :
    (∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt (fun z => Real.sin (π / d * z))
        (π / d * Real.cos (π / d * z)) z) ∧
      ContinuousOn (fun z => π / d * Real.cos (π / d * z)) (Set.Icc 0 d) ∧
      Real.sin (π / d * 0) = 0 ∧ Real.sin (π / d * d) = 0 := by
  refine ⟨fun z _ => ?_, by fun_prop, by simp, ?_⟩
  · refine ((hasDerivAt_id' z).const_mul (π / d)).sin.congr_deriv ?_
    ring
  · rw [div_mul_cancel₀ π hd.ne', Real.sin_pi]

/-- **Splay-mode energy.** `Q_E[sin(πz/d)] = (d/2)(K (π/d)² − ε₀ Δε E²)`. -/
theorem freedericksz_sine_mode {d : ℝ} (hd : 0 < d) (K ε₀ Δε E : ℝ) :
    freederickszQuadratic K ε₀ Δε E d (fun z => Real.sin (π / d * z))
        (fun z => π / d * Real.cos (π / d * z)) =
      d / 2 * (K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2) := by
  show ∫ z in (0 : ℝ)..d,
      (K * (π / d * Real.cos (π / d * z)) ^ 2 - ε₀ * Δε * E ^ 2 * Real.sin (π / d * z) ^ 2) = _
  have hfun : (fun z : ℝ =>
      K * (π / d * Real.cos (π / d * z)) ^ 2 - ε₀ * Δε * E ^ 2 * Real.sin (π / d * z) ^ 2) =
      fun z => K * (π / d) ^ 2 * Real.cos (π / d * z) ^ 2 -
        ε₀ * Δε * E ^ 2 * Real.sin (π / d * z) ^ 2 := by
    funext z
    ring
  rw [hfun, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun z : ℝ => K * (π / d) ^ 2 * Real.cos (π / d * z) ^ 2)
        |>.intervalIntegrable 0 d)
      ((by fun_prop : Continuous fun z : ℝ => ε₀ * Δε * E ^ 2 * Real.sin (π / d * z) ^ 2)
        |>.intervalIntegrable 0 d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_mode hd, integral_sin_sq_mode hd]
  ring

/-- **Marginal stability at threshold.** At `E = E_c`, `Q_E[θ] ≥ 0` for every admissible `θ`,
and the splay mode `sin(πz/d)` gives `Q_E = 0`. -/
theorem freedericksz_marginal_at_threshold {d K ε₀ Δε : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hε₀ : 0 < ε₀) (hΔε : 0 < Δε) :
    (∀ θ θ' : ℝ → ℝ, (∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z) →
        ContinuousOn θ' (Set.Icc 0 d) → θ 0 = 0 → θ d = 0 →
        0 ≤ freederickszQuadratic K ε₀ Δε (freederickszCriticalField K ε₀ Δε d) d θ θ') ∧
      freederickszQuadratic K ε₀ Δε (freederickszCriticalField K ε₀ Δε d) d
        (fun z => Real.sin (π / d * z)) (fun z => π / d * Real.cos (π / d * z)) = 0 := by
  have hc := freedericksz_critical_sq hd hK hε₀ hΔε
  refine ⟨fun θ θ' hθ hθ' h0 hd0 => ?_, ?_⟩
  · have hlow := freedericksz_quadratic_lower_bound (ε₀ := ε₀) (Δε := Δε)
      (E := freederickszCriticalField K ε₀ Δε d) hd hK θ θ' hθ hθ' h0 hd0
    have hzero : K * (π / d) ^ 2 - ε₀ * Δε * freederickszCriticalField K ε₀ Δε d ^ 2 = 0 := by
      linarith
    rw [hzero, zero_mul] at hlow
    exact hlow
  · rw [freedericksz_sine_mode hd]
    have hzero : K * (π / d) ^ 2 - ε₀ * Δε * freederickszCriticalField K ε₀ Δε d ^ 2 = 0 := by
      linarith
    rw [hzero, mul_zero]

/-- **Instability above threshold.** For `E > E_c` the splay mode lowers the energy:
`Q_E[sin(πz/d)] < 0`. -/
theorem freedericksz_unstable_above {d K ε₀ Δε E : ℝ} (hd : 0 < d) (hK : 0 < K) (hε₀ : 0 < ε₀)
    (hΔε : 0 < Δε) (hAbove : freederickszCriticalField K ε₀ Δε d < E) :
    freederickszQuadratic K ε₀ Δε E d (fun z => Real.sin (π / d * z))
      (fun z => π / d * Real.cos (π / d * z)) < 0 := by
  rw [freedericksz_sine_mode hd]
  have hc := freedericksz_critical_sq hd hK hε₀ hΔε
  have hEc0 : 0 ≤ freederickszCriticalField K ε₀ Δε d := by
    unfold freederickszCriticalField
    exact mul_nonneg (div_pos Real.pi_pos hd).le (Real.sqrt_nonneg _)
  have hsq : freederickszCriticalField K ε₀ Δε d ^ 2 < E ^ 2 := by nlinarith
  have hlt := mul_lt_mul_of_pos_left hsq (mul_pos hε₀ hΔε)
  have hneg : K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2 < 0 := by linarith
  exact mul_neg_of_pos_of_neg (by linarith) hneg

end Coelestis.SoftMatter
