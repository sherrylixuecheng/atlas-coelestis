import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semiclassical acceleration theorem `ħ k̇ = F` for a tight-binding chain (Houston states)

**Theory.** A Bloch electron in a uniform external force `F` changes its crystal momentum at
the rate `ħ dk/dt = F` (for an electron in an electric field `E`, `F = −eE`). In the
nearest-neighbour tight-binding chain this holds exactly: the accelerated Bloch (Houston) state

  `ψₙ(τ) = exp(i θ(τ) n − (i/ħ) ∫₀^τ ε(θ(s)) ds)`,   `θ(τ) = θ₀ + F a τ / ħ`,   `ε(θ) = −2t cos θ`,

solves the time-dependent Schrödinger equation

  `iħ ∂τ ψₙ = −t (ψₙ₊₁ + ψₙ₋₁) − F a n ψₙ`

at every site `n` and every time `τ`. At each time `ψ(τ)` is a Bloch state of crystal momentum
`θ(τ)` (per cell): `ψₙ₊₁(τ) = e^{iθ(τ)} ψₙ(τ)`. Hence its crystal momentum evolves by
`ħ θ̇ = F a`, i.e. `ħ k̇ = F` for the wavevector `k = θ / a` (units of inverse length).

**Setting and conventions.** Sites are indexed by `ℤ` with lattice spacing `a`; states are
arbitrary functions `ℤ → ℂ` and the Hamiltonian acts pointwise (no `ℓ²` normalisation is used;
the Houston state has `|ψₙ| = 1` at every site). Hopping enters with the sign `−t`, so the band
is `ε(θ) = −2t cos θ` (BS-30's chain example with `θ = k a`). The force `F` acts on the particle,
i.e. the potential energy at site `n` is `−F a n`; for an electron of charge `−e` in a field `E`
put `F = −e E`. Compared with BS-18 (`(Hψ)ₘ = (E₀ + mΔ)ψₘ − t(ψₘ₊₁ + ψₘ₋₁)`), this is
`E₀ = 0`, `Δ = −F a`. Physical assumptions are explicit hypotheses: `ħ ≠ 0` for the
Schrödinger equation and the acceleration theorem, `a ≠ 0` to convert to `k = θ / a`,
`F a ≠ 0` (equivalently `F ≠ 0`, `a ≠ 0`) for the Bloch period and the oscillation amplitude.

**Version.** Exact single-band tight-binding version (one orbital per cell, nearest-neighbour
hopping, uniform force, pointwise on `ℤ`). Not the general continuum or multiband statement.

**Results.**
* `houstonState_succ`: `ψₙ₊₁(τ) = e^{iθ(τ)} ψₙ(τ)` (the Houston state is a Bloch state of
  crystal momentum `θ(τ)`); `houstonState_zero_time`: at `τ = 0` it is the Bloch state `e^{iθ₀ n}`.
* `houstonState_hasDerivAt`, `houstonState_schrodinger`: the time-dependent Schrödinger
  equation `iħ ∂τ ψₙ = (H ψ)ₙ` holds pointwise.
* `houstonPhase_hasDerivAt`, `acceleration_theorem`: `ħ θ̇ = F a` and `ħ k̇ = F` with
  `k = θ / a`; `electron_acceleration_theorem`: `ħ k̇ = −e E` for `F = −eE`.
* `houstonPhase_add_blochPeriod`, `exp_houstonPhase_add_blochPeriod`: after the Bloch period
  `T = 2πħ/(F a)` the crystal momentum has advanced by exactly one reciprocal-lattice vector
  (`θ ↦ θ + 2π`), so the Bloch factor `e^{iθ}` returns.
* `semiclassicalPosition_hasDerivAt`: the semiclassical position
  `x(τ) = x₀ + (ε(θ(τ)) − ε(θ₀)) / F` satisfies `ẋ = v(θ(τ))` with BS-30's chain band
  velocity `v(θ) = ħ⁻¹ · 2 t a sin θ`; `semiclassicalPosition_add_blochPeriod`: `x` is
  `T`-periodic (Bloch oscillation); `semiclassicalPosition_dist_le` and
  `semiclassicalPosition_amplitude`: the peak-to-peak real-space amplitude is exactly `4|t|/|F|`.

**Proof sketch.** `ψₙ` is `exp` of a differentiable phase; the dynamical phase is
differentiated by the fundamental theorem of calculus. Writing `ψₙ±₁ = e^{±iθ} ψₙ` and
`e^{iθ} + e^{−iθ} = 2 cos θ` turns the right-hand side into `(ε(θ) − F a n) ψₙ`, which is
`iħ` times the derivative. The Bloch-period and amplitude statements are trigonometry.

**Not covered.** The acceleration theorem for wavepackets or for general (continuum, multiband)
Bloch Hamiltonians; that the semiclassical `x(τ)` is the position expectation of a quantum
wavepacket; interband (Zener) tunnelling and Berry-curvature corrections; `ℓ²`-normalisable
states (the Houston state is a plane wave). BS-30 gives the band velocity and BS-18 the
Wannier–Stark ladder and the quantum recurrence at the Bloch period.

Written by Claude Opus 5.5 medium. Catalogue id: not yet assigned (proposed for direction 49).
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

noncomputable section

open Complex

/-- The nearest-neighbour tight-binding band `ε(θ) = −2t cos θ`, `θ = k a` the crystal momentum
per cell. -/
def houstonBand (t θ : ℝ) : ℝ :=
  -2 * t * Real.cos θ

/-- The tight-binding chain in a uniform force `F` (potential energy `−F a n` at site `n`):
`(Hψ)ₙ = −t (ψₙ₊₁ + ψₙ₋₁) − F a n ψₙ`, acting pointwise on `ψ : ℤ → ℂ`. -/
def forceChainHamiltonian (t F a : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(t : ℂ) * (ψ (n + 1) + ψ (n - 1)) - (F : ℂ) * (a : ℂ) * (n : ℂ) * ψ n

/-- The crystal momentum per cell of the Houston state, `θ(τ) = θ₀ + F a τ / ħ`. -/
def houstonPhase (hbar F a θ₀ τ : ℝ) : ℝ :=
  θ₀ + F * a * τ / hbar

/-- The dynamical phase `∫₀^τ ε(θ(s)) ds`. -/
def houstonDynPhase (hbar t F a θ₀ τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, houstonBand t (houstonPhase hbar F a θ₀ s)

/-- The Houston (accelerated Bloch) state `ψₙ(τ) = exp(i θ(τ) n − (i/ħ) ∫₀^τ ε(θ(s)) ds)`. -/
def houstonState (hbar t F a θ₀ τ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((houstonPhase hbar F a θ₀ τ : ℂ) * (n : ℂ)) -
    Complex.I * ((houstonDynPhase hbar t F a θ₀ τ : ℂ) / (hbar : ℂ)))

/-- The Bloch period `T = 2πħ / (F a)`. -/
def houstonBlochPeriod (hbar F a : ℝ) : ℝ :=
  2 * Real.pi * hbar / (F * a)

/-- BS-30's chain band velocity `v(θ) = ħ⁻¹ · 2 t a sin θ` at crystal momentum `θ = k a`. -/
def houstonVelocity (hbar t a θ : ℝ) : ℝ :=
  hbar⁻¹ * (2 * t * a * Real.sin θ)

/-- The semiclassical position `x(τ) = x₀ + (ε(θ(τ)) − ε(θ₀)) / F` (energy conservation
`ε(θ(τ)) − F x(τ) = const`). -/
def semiclassicalPosition (hbar t F a θ₀ x₀ τ : ℝ) : ℝ :=
  x₀ + (houstonBand t (houstonPhase hbar F a θ₀ τ) - houstonBand t θ₀) / F

/-- The crystal momentum per cell changes at the constant rate `θ̇ = F a / ħ`. -/
theorem houstonPhase_hasDerivAt (hbar F a θ₀ τ : ℝ) :
    HasDerivAt (houstonPhase hbar F a θ₀) (F * a / hbar) τ := by
  have h := ((hasDerivAt_id τ).const_mul (F * a)).div_const hbar
  have h2 := h.const_add θ₀
  convert h2 using 1
  · funext s; simp [houstonPhase, mul_assoc]
  · simp

private lemma continuous_houstonBand_comp (hbar t F a θ₀ : ℝ) :
    Continuous fun s => houstonBand t (houstonPhase hbar F a θ₀ s) := by
  unfold houstonBand houstonPhase
  fun_prop

/-- **Bloch character.** The Houston state is a Bloch state of crystal momentum `θ(τ)`:
`ψₙ₊₁(τ) = e^{iθ(τ)} ψₙ(τ)`. -/
theorem houstonState_succ (hbar t F a θ₀ τ : ℝ) (n : ℤ) :
    houstonState hbar t F a θ₀ τ (n + 1) =
      Complex.exp (Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ)) *
        houstonState hbar t F a θ₀ τ n := by
  unfold houstonState
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- At `τ = 0` the Houston state is the Bloch plane wave `e^{iθ₀ n}`. -/
theorem houstonState_zero_time (hbar t F a θ₀ : ℝ) (n : ℤ) :
    houstonState hbar t F a θ₀ 0 n = Complex.exp (Complex.I * ((θ₀ : ℂ) * (n : ℂ))) := by
  simp [houstonState, houstonDynPhase, houstonPhase]

/-- **Time derivative of the Houston state.** For `ħ ≠ 0`,
`∂τ ψₙ = (iħ)⁻¹ (H ψ(τ))ₙ`. -/
theorem houstonState_hasDerivAt (hbar t F a θ₀ τ : ℝ) (hħ : hbar ≠ 0) (n : ℤ) :
    HasDerivAt (fun s => houstonState hbar t F a θ₀ s n)
      ((Complex.I * (hbar : ℂ))⁻¹ *
        forceChainHamiltonian t F a (houstonState hbar t F a θ₀ τ) n) τ := by
  have hθ := (houstonPhase_hasDerivAt hbar F a θ₀ τ).ofReal_comp
  have hΦ := ((continuous_houstonBand_comp hbar t F a θ₀).integral_hasStrictDerivAt 0 τ
    ).hasDerivAt.ofReal_comp
  have hg := ((hθ.mul_const (n : ℂ)).const_mul Complex.I).sub
    ((hΦ.div_const (hbar : ℂ)).const_mul Complex.I)
  have hE := hg.cexp
  have hħC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hup := houstonState_succ hbar t F a θ₀ τ n
  have hdown : houstonState hbar t F a θ₀ τ (n - 1) =
      Complex.exp (-(Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ))) *
        houstonState hbar t F a θ₀ τ n := by
    have h := houstonState_succ hbar t F a θ₀ τ (n - 1)
    rw [sub_add_cancel] at h
    rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hcos : Complex.exp (Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ)) +
      Complex.exp (-(Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ))) =
      2 * Complex.cos (houstonPhase hbar F a θ₀ τ : ℂ) := by
    rw [Complex.two_cos]; ring_nf
  convert hE using 1
  · rfl
  change _ = houstonState hbar t F a θ₀ τ n * _
  unfold forceChainHamiltonian
  rw [hup, hdown]
  generalize houstonState hbar t F a θ₀ τ n = ψ
  generalize Complex.exp (Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ)) = e₁ at hcos ⊢
  generalize Complex.exp (-(Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ))) = e₂ at hcos ⊢
  simp only [houstonBand]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp
  linear_combination (-(ψ * (t : ℂ))) * hcos -
    (2 * ψ * (t : ℂ) * Complex.cos (houstonPhase hbar F a θ₀ τ : ℂ) +
      ψ * (F : ℂ) * (a : ℂ) * (n : ℂ)) * hI

/-- **Time-dependent Schrödinger equation** `iħ ∂τ ψₙ = −t (ψₙ₊₁ + ψₙ₋₁) − F a n ψₙ` for the
Houston state, at every site and every time. -/
theorem houstonState_schrodinger (hbar t F a θ₀ τ : ℝ) (hħ : hbar ≠ 0) (n : ℤ) :
    Complex.I * (hbar : ℂ) * deriv (fun s => houstonState hbar t F a θ₀ s n) τ =
      forceChainHamiltonian t F a (houstonState hbar t F a θ₀ τ) n := by
  rw [(houstonState_hasDerivAt hbar t F a θ₀ τ hħ n).deriv, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)), one_mul]

/-- **Acceleration theorem** `ħ k̇ = F` for the wavevector `k(τ) = θ(τ) / a` of the Houston
state. -/
theorem acceleration_theorem (hbar F a θ₀ τ : ℝ) (hħ : hbar ≠ 0) (ha : a ≠ 0) :
    hbar * deriv (fun s => houstonPhase hbar F a θ₀ s / a) τ = F := by
  rw [((houstonPhase_hasDerivAt hbar F a θ₀ τ).div_const a).deriv]
  field_simp

/-- **Acceleration theorem for an electron** (charge `−e`) in a field `E`:
`ħ k̇ = −e E`. -/
theorem electron_acceleration_theorem (hbar e E a θ₀ τ : ℝ) (hħ : hbar ≠ 0) (ha : a ≠ 0) :
    hbar * deriv (fun s => houstonPhase hbar (-e * E) a θ₀ s / a) τ = -e * E :=
  acceleration_theorem hbar (-e * E) a θ₀ τ hħ ha

/-- After one Bloch period `T = 2πħ/(F a)` the crystal momentum per cell advances by `2π`. -/
theorem houstonPhase_add_blochPeriod (hbar F a θ₀ τ : ℝ) (hħ : hbar ≠ 0) (hFa : F * a ≠ 0) :
    houstonPhase hbar F a θ₀ (τ + houstonBlochPeriod hbar F a) =
      houstonPhase hbar F a θ₀ τ + 2 * Real.pi := by
  have hF : F ≠ 0 := left_ne_zero_of_mul hFa
  have ha : a ≠ 0 := right_ne_zero_of_mul hFa
  unfold houstonPhase houstonBlochPeriod
  field_simp
  ring

/-- The Bloch factor `e^{iθ}` of the Houston state is `T`-periodic: the crystal momentum returns
modulo a reciprocal-lattice vector. -/
theorem exp_houstonPhase_add_blochPeriod (hbar F a θ₀ τ : ℝ) (hħ : hbar ≠ 0)
    (hFa : F * a ≠ 0) :
    Complex.exp (Complex.I * (houstonPhase hbar F a θ₀ (τ + houstonBlochPeriod hbar F a) : ℂ)) =
      Complex.exp (Complex.I * (houstonPhase hbar F a θ₀ τ : ℂ)) := by
  rw [houstonPhase_add_blochPeriod hbar F a θ₀ τ hħ hFa]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h : Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by ring
  rw [h, Complex.exp_two_pi_mul_I, mul_one]

/-- **Semiclassical velocity equation.** For `F ≠ 0`, `ẋ(τ) = v(θ(τ))` with BS-30's band
velocity `v(θ) = ħ⁻¹ · 2 t a sin θ`. -/
theorem semiclassicalPosition_hasDerivAt (hbar t F a θ₀ x₀ τ : ℝ) (hF : F ≠ 0) :
    HasDerivAt (semiclassicalPosition hbar t F a θ₀ x₀)
      (houstonVelocity hbar t a (houstonPhase hbar F a θ₀ τ)) τ := by
  have hθ := houstonPhase_hasDerivAt hbar F a θ₀ τ
  have hc := (hθ.cos.const_mul (-2 * t)).sub_const (houstonBand t θ₀)
  have h := (hc.div_const F).const_add x₀
  convert h using 1
  · funext s; simp [semiclassicalPosition, houstonBand]
  unfold houstonVelocity
  field_simp

/-- **Bloch oscillation.** The semiclassical position is periodic with the Bloch period. -/
theorem semiclassicalPosition_add_blochPeriod (hbar t F a θ₀ x₀ τ : ℝ) (hħ : hbar ≠ 0)
    (hFa : F * a ≠ 0) :
    semiclassicalPosition hbar t F a θ₀ x₀ (τ + houstonBlochPeriod hbar F a) =
      semiclassicalPosition hbar t F a θ₀ x₀ τ := by
  unfold semiclassicalPosition
  rw [houstonPhase_add_blochPeriod hbar F a θ₀ τ hħ hFa]
  simp [houstonBand, Real.cos_add_two_pi]

/-- The semiclassical orbit stays within a real-space window of width `4|t|/|F|`. -/
theorem semiclassicalPosition_dist_le (hbar t F a θ₀ x₀ τ τ' : ℝ) :
    |semiclassicalPosition hbar t F a θ₀ x₀ τ - semiclassicalPosition hbar t F a θ₀ x₀ τ'| ≤
      4 * |t| / |F| := by
  unfold semiclassicalPosition houstonBand
  set c := Real.cos (houstonPhase hbar F a θ₀ τ)
  set c' := Real.cos (houstonPhase hbar F a θ₀ τ')
  have hrw : x₀ + (-2 * t * c - -2 * t * Real.cos θ₀) / F -
      (x₀ + (-2 * t * c' - -2 * t * Real.cos θ₀) / F) = 2 * t * (c' - c) / F := by ring
  rw [hrw, abs_div, abs_mul, abs_mul]
  rcases eq_or_ne F 0 with hF | hF
  · simp [hF]
  have hFpos : 0 < |F| := abs_pos.mpr hF
  rw [div_le_div_iff_of_pos_right hFpos]
  have hcc : |c' - c| ≤ 2 := by
    have h1 := Real.abs_cos_le_one (houstonPhase hbar F a θ₀ τ)
    have h2 := Real.abs_cos_le_one (houstonPhase hbar F a θ₀ τ')
    calc |c' - c| ≤ |c'| + |c| := abs_sub _ _
      _ ≤ 2 := by linarith
  have ht := abs_nonneg t
  calc |(2 : ℝ)| * |t| * |c' - c| ≤ |(2 : ℝ)| * |t| * 2 := by gcongr
    _ = 4 * |t| := by norm_num; ring

/-- **Amplitude of the Bloch oscillation.** For `ħ ≠ 0`, `F a ≠ 0`, the semiclassical orbit
attains the full peak-to-peak width `4|t|/|F|`. -/
theorem semiclassicalPosition_amplitude (hbar t F a θ₀ x₀ : ℝ) (hħ : hbar ≠ 0)
    (hFa : F * a ≠ 0) :
    ∃ τ τ' : ℝ,
      |semiclassicalPosition hbar t F a θ₀ x₀ τ - semiclassicalPosition hbar t F a θ₀ x₀ τ'| =
        4 * |t| / |F| := by
  have hF : F ≠ 0 := left_ne_zero_of_mul hFa
  have ha : a ≠ 0 := right_ne_zero_of_mul hFa
  refine ⟨(Real.pi - θ₀) * hbar / (F * a), -θ₀ * hbar / (F * a), ?_⟩
  have h1 : houstonPhase hbar F a θ₀ ((Real.pi - θ₀) * hbar / (F * a)) = Real.pi := by
    unfold houstonPhase; field_simp; ring
  have h2 : houstonPhase hbar F a θ₀ (-θ₀ * hbar / (F * a)) = 0 := by
    unfold houstonPhase; field_simp; ring
  unfold semiclassicalPosition houstonBand
  rw [h1, h2, Real.cos_pi, Real.cos_zero]
  have hrw : x₀ + (-2 * t * -1 - -2 * t * Real.cos θ₀) / F -
      (x₀ + (-2 * t * 1 - -2 * t * Real.cos θ₀) / F) = 4 * t / F := by ring
  rw [hrw, abs_div, abs_mul]
  norm_num

end

end Coelestis.SolidElectronic
