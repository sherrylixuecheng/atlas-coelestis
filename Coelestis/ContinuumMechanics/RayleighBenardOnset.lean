import Coelestis.ContinuumMechanics.RayleighBenard
import Coelestis.ContinuumMechanics.RayleighBenardGrowth
import Coelestis.ContinuumMechanics.RayleighBenardSineModes
import Coelestis.ContinuumMechanics.RayleighBenardDynamicProfiles

/-!
# FL-20 · Rayleigh–Bénard onset for free-free plates: assembly

Setting: the linearized Boussinesq equations about the conduction state between
stress-free, isothermal plates at z = 0 and z = 1 (nondimensional), after
horizontal Fourier separation with wavenumber k and pressure elimination, in
the vertical normal-mode form of `RayleighBenardDynamicProfiles`. With
L = d²/dz² − k² acting on real and imaginary parts (`rayleighComplexVertical`),
a normal mode with complex growth rate σ is a pair of complex profiles (w, θ) with

  Pr L²w − σ Lw = Pr Ra k² θ,   σ θ − Lθ = w,

w = θ = Lw = 0 at both plates, w not identically zero on [0, 1], and the real
and imaginary parts of w, θ and Lw of class C². `RayleighBenardNondecayingMode`
bundles exactly these hypotheses of `rayleigh_benard_nondamped_vertical_profile`
together with Re σ ≥ 0.

What this module proves:
* `rayleigh_benard_growing_sine_mode`: the σ ≠ 0 analogue of
  `rayleigh_benard_sine_mode_iff`. For q = k² + π² and a real σ ≥ 0 with
  (σ + q)(σ + Pr q) q = Pr Ra k², the profiles w = sin(πz),
  θ = sin(πz)/(σ + q) form a nondecaying normal mode.
* `rayleigh_benard_onset` (headline): for Pr > 0,
  a nondecaying normal mode exists for some wavenumber k > 0 iff
  Ra ≥ 27π⁴/4; every nondecaying normal mode has Im σ = 0 (exchange of
  stabilities); for Ra ≥ 27π⁴/4 such a mode exists at k_c = π/√2 with a real
  growth rate σ ≥ 0; and the stationary neutral curve (k² + n²π²)³/k² is
  bounded below by 27π⁴/4 for every k > 0 and n ≥ 1, with equality at
  k = k_c, n = 1.

Assumptions: Pr > 0 is an explicit hypothesis (it is a hypothesis of the
FL-20 drafts). Modes are the C² normal modes described above; no other
smoothness class is considered.

Proof sketch: necessity is `rayleigh_benard_nondamped_vertical_profile`
(sine completeness and projection to the characteristic polynomial, then
FL-45.1 and the FL-40 lower bound). Sufficiency takes k = k_c, where
q³/k² = 27π⁴/4 (FL-40.3); FL-45.2 gives a real root σ ≥ 0 of the
characteristic equation, and the realization lemma turns it into a mode.
The realization lemma computes L sin(πz) = −q sin(πz) and checks the two
equations, the plate conditions and the regularity directly.

Not covered: the initial-value problem (growth of arbitrary perturbations, as
opposed to normal modes); rigid (no-slip) plates; nonlinear stability of the
conduction state below onset. Catalogue id: FL-20.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- A nondecaying vertical normal mode of the separated free-free problem: Re σ ≥ 0
and exactly the hypotheses of `rayleigh_benard_nondamped_vertical_profile`. -/
def RayleighBenardNondecayingMode (k Pr Ra : ℝ) (σ : ℂ) (w θ : ℝ → ℂ) : Prop :=
  0 ≤ σ.re ∧
  ContDiff ℝ 2 (fun z => (w z).re) ∧ ContDiff ℝ 2 (fun z => (w z).im) ∧
  ContDiff ℝ 2 (fun z => (θ z).re) ∧ ContDiff ℝ 2 (fun z => (θ z).im) ∧
  ContDiff ℝ 2 (fun z => (rayleighComplexVertical k w z).re) ∧
  ContDiff ℝ 2 (fun z => (rayleighComplexVertical k w z).im) ∧
  w 0 = 0 ∧ w 1 = 0 ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
  rayleighComplexVertical k w 0 = 0 ∧ rayleighComplexVertical k w 1 = 0 ∧
  (∃ z ∈ Set.Icc (0 : ℝ) 1, w z ≠ 0) ∧
  (∀ z, (Pr : ℂ) * rayleighComplexVertical k (rayleighComplexVertical k w) z -
      σ * rayleighComplexVertical k w z = ((Pr * Ra * k ^ 2 : ℝ) : ℂ) * θ z) ∧
  (∀ z, σ * θ z - rayleighComplexVertical k θ z = w z)

private theorem onset_sine_deriv_two (A z : ℝ) :
    deriv (deriv (rayleighBenardSine 1 A)) z = -Real.pi ^ 2 * rayleighBenardSine 1 A z := by
  have hArg (x : ℝ) : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hD : deriv (rayleighBenardSine 1 A) = fun x => (A * Real.pi) * Real.cos (Real.pi * x) := by
    funext x
    have hSin := ((hArg x).sin.const_mul A).deriv
    unfold rayleighBenardSine
    simp only [Nat.cast_one, one_mul]
    rw [hSin]
    ring
  rw [hD, ((hArg z).cos.const_mul (A * Real.pi)).deriv]
  unfold rayleighBenardSine
  simp only [Nat.cast_one, one_mul]
  ring

private theorem onset_vertical_sine (k A : ℝ) :
    rayleighBenardVertical k (rayleighBenardSine 1 A) =
      rayleighBenardSine 1 (-(k ^ 2 + Real.pi ^ 2) * A) := by
  funext z
  rw [rayleighBenardVertical, onset_sine_deriv_two]
  unfold rayleighBenardSine
  ring

private theorem onset_complex_vertical_ofReal (k : ℝ) (u : ℝ → ℝ) :
    rayleighComplexVertical k (fun z => (u z : ℂ)) =
      fun z => (rayleighBenardVertical k u z : ℂ) := by
  funext z
  apply Complex.ext
  · simp only [rayleighComplexVertical, Complex.ofReal_re]
  · simp only [rayleighComplexVertical, Complex.ofReal_im, rayleighBenardVertical]
    simp

private theorem onset_sine_contDiff (A : ℝ) : ContDiff ℝ 2 (rayleighBenardSine 1 A) := by
  unfold rayleighBenardSine
  fun_prop

private theorem onset_sine_zero (A : ℝ) : rayleighBenardSine 1 A 0 = 0 := by
  simp [rayleighBenardSine]

private theorem onset_sine_one (A : ℝ) : rayleighBenardSine 1 A 1 = 0 := by
  simp [rayleighBenardSine]

/-- Growing-mode realization (the σ ≠ 0 analogue of `rayleigh_benard_sine_mode_iff`):
a real root σ ≥ 0 of (σ + q)(σ + Pr q) q = Pr Ra k² with q = k² + π² is the growth rate
of the normal mode w = sin(πz), θ = sin(πz)/(σ + q). -/
theorem rayleigh_benard_growing_sine_mode (k Pr Ra σ : ℝ) (hσ : 0 ≤ σ)
    (hdisp : (σ + (k ^ 2 + Real.pi ^ 2)) * (σ + Pr * (k ^ 2 + Real.pi ^ 2)) *
      (k ^ 2 + Real.pi ^ 2) = Pr * Ra * k ^ 2) :
    RayleighBenardNondecayingMode k Pr Ra (σ : ℂ)
      (fun z => (rayleighBenardSine 1 1 z : ℂ))
      (fun z => (rayleighBenardSine 1 (1 / (σ + (k ^ 2 + Real.pi ^ 2))) z : ℂ)) := by
  set q := k ^ 2 + Real.pi ^ 2 with hqdef
  have hq : 0 < q := by positivity
  have hσq : σ + q ≠ 0 := by positivity
  have hLw := onset_complex_vertical_ofReal k (rayleighBenardSine 1 1)
  have hLθ := onset_complex_vertical_ofReal k (rayleighBenardSine 1 (1 / (σ + q)))
  have hV (A : ℝ) : rayleighBenardVertical k (rayleighBenardSine 1 A) =
      rayleighBenardSine 1 (-q * A) := onset_vertical_sine k A
  have hLLw : rayleighComplexVertical k (rayleighComplexVertical k
      (fun z => (rayleighBenardSine 1 1 z : ℂ))) =
      fun z => (rayleighBenardSine 1 (-q * (-q * 1)) z : ℂ) := by
    rw [hLw, onset_complex_vertical_ofReal, hV, hV]
  rw [hV] at hLw hLθ
  refine ⟨by simpa using hσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using onset_sine_contDiff 1
  · simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)))
  · simpa using onset_sine_contDiff _
  · simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)))
  · rw [hLw]; simpa using onset_sine_contDiff _
  · rw [hLw]; simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)))
  · simp [onset_sine_zero]
  · simp [onset_sine_one]
  · simp [onset_sine_zero]
  · simp [onset_sine_one]
  · rw [hLw]; simp [onset_sine_zero]
  · rw [hLw]; simp [onset_sine_one]
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h : rayleighBenardSine 1 1 (1 / 2) = 1 := by
      have harg : ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 := by push_cast; ring
      rw [rayleighBenardSine, harg, Real.sin_pi_div_two, one_mul]
    dsimp only
    rw [h]
    exact one_ne_zero
  · intro z
    rw [hLLw, hLw]
    have hreal : Pr * rayleighBenardSine 1 (-q * (-q * 1)) z -
        σ * rayleighBenardSine 1 (-q * 1) z =
        Pr * Ra * k ^ 2 * rayleighBenardSine 1 (1 / (σ + q)) z := by
      unfold rayleighBenardSine
      rw [← hdisp]
      field_simp
      ring
    dsimp only
    exact_mod_cast hreal
  · intro z
    rw [hLθ]
    have hreal : σ * rayleighBenardSine 1 (1 / (σ + q)) z -
        rayleighBenardSine 1 (-q * (1 / (σ + q))) z = rayleighBenardSine 1 1 z := by
      unfold rayleighBenardSine
      field_simp
      ring
    dsimp only
    exact_mod_cast hreal

/-- FL-20 headline. For Pr > 0: a nondecaying normal mode exists for some horizontal
wavenumber iff Ra ≥ 27π⁴/4; every nondecaying mode is non-oscillatory; above
threshold a mode with real growth rate σ ≥ 0 exists at k_c = π/√2; and 27π⁴/4 is the
minimum of the stationary neutral curve, attained at k_c in the fundamental mode. -/
theorem rayleigh_benard_onset (Pr Ra : ℝ) (hPr : 0 < Pr) :
    ((∃ k : ℝ, 0 < k ∧ ∃ (σ : ℂ) (w θ : ℝ → ℂ),
        RayleighBenardNondecayingMode k Pr Ra σ w θ) ↔ 27 * Real.pi ^ 4 / 4 ≤ Ra) ∧
    (∀ (k : ℝ) (σ : ℂ) (w θ : ℝ → ℂ), 0 < k →
        RayleighBenardNondecayingMode k Pr Ra σ w θ → σ.im = 0) ∧
    (27 * Real.pi ^ 4 / 4 ≤ Ra → ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
        RayleighBenardNondecayingMode (Real.pi / Real.sqrt 2) Pr Ra (σ : ℂ) w θ) ∧
    ((∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
        27 * Real.pi ^ 4 / 4 ≤ (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2) ∧
      ((Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 /
        (Real.pi / Real.sqrt 2) ^ 2 = 27 * Real.pi ^ 4 / 4) := by
  have hNec (k : ℝ) (σ : ℂ) (w θ : ℝ → ℂ) (hk : 0 < k)
      (hMode : RayleighBenardNondecayingMode k Pr Ra σ w θ) :
      σ.im = 0 ∧ 27 * Real.pi ^ 4 / 4 ≤ Ra := by
    obtain ⟨hσ, hwR, hwI, hθR, hθI, hLwR, hLwI, hw₀, hw₁, hθ₀, hθ₁, hL₀, hL₁, hne,
      hMomentum, hHeat⟩ := hMode
    exact rayleigh_benard_nondamped_vertical_profile k Pr Ra σ hk hPr hσ w θ hwR hwI hθR hθI
      hLwR hLwI hw₀ hw₁ hθ₀ hθ₁ hL₀ hL₁ hne hMomentum hHeat
  obtain ⟨hkc, hmin⟩ := rayleigh_benard_free_free_neutral_minimum
  have hSuff (hRa : 27 * Real.pi ^ 4 / 4 ≤ Ra) : ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
      RayleighBenardNondecayingMode (Real.pi / Real.sqrt 2) Pr Ra (σ : ℂ) w θ := by
    set kc := Real.pi / Real.sqrt 2
    have hq : 0 < kc ^ 2 + Real.pi ^ 2 := by positivity
    have hthr : (kc ^ 2 + Real.pi ^ 2) ^ 3 / kc ^ 2 ≤ Ra := by
      rw [one_mul] at hmin
      rw [hmin]
      exact hRa
    obtain ⟨σ, hσ, hdisp⟩ :=
      rayleigh_benard_nondamped_mode_exists hq (sq_pos_of_pos hkc) hPr hthr
    exact ⟨σ, hσ, _, _, rayleigh_benard_growing_sine_mode kc Pr Ra σ hσ hdisp⟩
  refine ⟨⟨fun ⟨k, hk, σ, w, θ, hMode⟩ => (hNec k σ w θ hk hMode).2, fun hRa => ?_⟩,
    fun k σ w θ hk hMode => (hNec k σ w θ hk hMode).1, hSuff,
    fun k n hk hn => rayleigh_benard_free_free_neutral_lower_bound hk hn, hmin⟩
  obtain ⟨σ, -, w, θ, hMode⟩ := hSuff hRa
  exact ⟨_, hkc, σ, w, θ, hMode⟩

end Coelestis.ContinuumMechanics
