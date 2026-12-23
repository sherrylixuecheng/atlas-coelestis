import Mathlib

/-!
# Warburg impedance of semi-infinite linear diffusion

**Theory.** A small sinusoidal surface flux `Re(j̃ e^{iωt})` of an electroactive species into a
solution occupying `x ≥ 0` drives, by Fick's second law `∂c/∂t = D ∂²c/∂x²`, a concentration
perturbation `Re(c̃(x) e^{iωt})` whose phasor solves the frequency-domain boundary problem

  `i ω c̃ = D c̃″` on `x ≥ 0`,  `−D c̃′(0) = j̃`,  `c̃` bounded.

With `k = (1 + i) √(ω/(2D))` (so `k² = iω/D`, `Re k > 0`) the unique bounded solution is
`c̃(x) = j̃/(D k) · e^{−k x}`, and the concentration impedance is

  `c̃(0)/j̃ = 1/(D k) = (1 − i)/√(2 D ω)`,

phase `−45°` and modulus `∝ ω^{−1/2}` (Warburg 1899). Multiplying by a linearised
concentration-to-potential factor `β` gives the Warburg form `Z(ω) = σ ω^{−1/2} (1 − i)` with
`σ = β/√(2D)`.

**Results.**
* `warburgK_sq`: `D k² = i ω`; `warburgK_re_pos`: `Re k > 0`.
* `warburg_profile_diffusion`: the profile satisfies `i ω c̃(x) = D c̃″(x)` at every `x`.
* `warburg_profile_flux`: the surface flux condition `−D c̃′(0) = j̃`.
* `warburg_profile_bounded`: `‖c̃(x)‖ ≤ ‖j̃/(D k)‖` for `x ≥ 0`.
* `warburg_unique`: every `C²` solution on `x ≥ 0` (derivatives given as `HasDerivAt` at each
  `x ≥ 0`) of the diffusion equation and flux condition that is bounded on `x ≥ 0` equals the
  profile there.
* `warburg_impedance`: `1/(D k) = (1 − i)/√(2 D ω)`.
* `warburg_sigma_form`: for `j̃ ≠ 0` and any real factor `β`,
  `β c̃(0)/j̃ = (β/√(2D)/√ω) (1 − i)`.

**Setting and assumptions.** One space dimension, `D > 0` and `ω > 0` explicit hypotheses,
complex phasors `ℂ`, small-signal (linear) regime so that the phasor equation is the stated
linear ODE. The uniqueness class asks for two-sided derivatives at every `x ≥ 0` (including the
surface point) and boundedness on `x ≥ 0`. The factor `β` converting the surface concentration
phasor into a potential phasor is a hypothesis-level input: its Nernstian value
(`RT/(n²F² c*)`-type coefficients) is not stated or derived here.

Version: semi-infinite planar diffusion of one species, flux boundary condition.

**Not covered.** Finite-length Warburg elements (transmissive and reflective), the full Randles
circuit, both-species Warburg coefficients, the derivation of `β` from the Nernst equation, and
the time-domain justification of the phasor reduction. EC-29's high-frequency de Levie limit
has the same `(1 − i)ω^{−1/2}` shape but is a different model (porous electrode); no graph edge
is asserted here.

Proof sketch: `k² = (1+i)² ω/(2D) = iω/D`. The profile is a constant times `e^{−kx}`, so
`c̃′ = −k c̃` and `c̃″ = k² c̃`. For uniqueness, `A(x) = (k c − c′)/(2k) · e^{kx}` and
`B(x) = (k c + c′)/(2k) · e^{−kx}` have zero derivative on `x ≥ 0`, so
`c(x) = A(0) e^{−kx} + B(0) e^{kx}`; boundedness and `Re k > 0` force `B(0) = 0`, and the flux
condition fixes `A(0) = j̃/(D k)`.

Sources (pending verification): Warburg, Ann. Phys. 303, 493–499 (1899).
Catalogue id: EC-31 (related to EC-15, gap audit F row 16). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Complex

/-- Complex decay constant `k = (1 + i) √(ω/(2D))` of the diffusion wave. -/
noncomputable def warburgK (D ω : ℝ) : ℂ :=
  (1 + I) * (Real.sqrt (ω / (2 * D)) : ℂ)

/-- Concentration phasor `c̃(x) = j̃/(D k) · e^{−k x}` for surface flux phasor `j̃`. -/
noncomputable def warburgProfile (D ω : ℝ) (j : ℂ) (x : ℝ) : ℂ :=
  j / ((D : ℂ) * warburgK D ω) * cexp (-warburgK D ω * x)

/-- Derivative of `t ↦ e^{k t}` along the real line. -/
private lemma hasDerivAt_cexp_mul (k : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (k * t)) (k * cexp (k * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  refine (h1.const_mul k).cexp.congr_deriv ?_
  ring

/-- **Dispersion relation.** `D k² = i ω`, i.e. `k² = iω/D`. -/
theorem warburgK_sq {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    (D : ℂ) * warburgK D ω ^ 2 = I * ω := by
  have hnn : 0 ≤ ω / (2 * D) := (div_pos hω (mul_pos two_pos hD)).le
  have hsR : D * Real.sqrt (ω / (2 * D)) ^ 2 = ω / 2 := by
    rw [Real.sq_sqrt hnn, mul_div_assoc', mul_comm D ω, mul_div_mul_right ω 2 hD.ne']
  have hsC : (D : ℂ) * (Real.sqrt (ω / (2 * D)) : ℂ) ^ 2 = (ω : ℂ) / 2 := by
    exact_mod_cast hsR
  unfold warburgK
  linear_combination (1 + I) ^ 2 * hsC + ((ω : ℂ) / 2) * Complex.I_sq

/-- **Decay.** `Re k = √(ω/(2D)) > 0`. -/
theorem warburgK_re_pos {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) : 0 < (warburgK D ω).re := by
  have hre : (warburgK D ω).re = Real.sqrt (ω / (2 * D)) := by
    simp [warburgK, Complex.mul_re]
  rw [hre]
  exact Real.sqrt_pos.mpr (div_pos hω (mul_pos two_pos hD))

private lemma warburgK_ne_zero {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) : warburgK D ω ≠ 0 := by
  intro h
  have := warburgK_re_pos hD hω
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

private lemma warburgProfile_hasDerivAt (D ω : ℝ) (j : ℂ) (y : ℝ) :
    HasDerivAt (warburgProfile D ω j) (-warburgK D ω * warburgProfile D ω j y) y := by
  refine ((hasDerivAt_cexp_mul (-warburgK D ω) y).const_mul
    (j / ((D : ℂ) * warburgK D ω))).congr_deriv ?_
  unfold warburgProfile
  ring

/-- **The profile solves the phasor diffusion equation** `i ω c̃ = D c̃″` at every `x`. -/
theorem warburg_profile_diffusion {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) (x : ℝ) :
    I * ω * warburgProfile D ω j x = D * deriv (deriv (warburgProfile D ω j)) x := by
  have h1' : deriv (warburgProfile D ω j) =
      fun y => -warburgK D ω * warburgProfile D ω j y :=
    funext fun y => (warburgProfile_hasDerivAt D ω j y).deriv
  have h2 := (warburgProfile_hasDerivAt D ω j x).const_mul (-warburgK D ω)
  rw [h1', h2.deriv]
  linear_combination (-(warburgProfile D ω j x)) * warburgK_sq hD hω

/-- **Surface flux condition** `−D c̃′(0) = j̃`. -/
theorem warburg_profile_flux {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) :
    -(D : ℂ) * deriv (warburgProfile D ω j) 0 = j := by
  rw [(warburgProfile_hasDerivAt D ω j 0).deriv]
  unfold warburgProfile
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hk := warburgK_ne_zero hD hω
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  field_simp <;> ring

/-- **Boundedness.** On `x ≥ 0` the profile is bounded by its surface value. -/
theorem warburg_profile_bounded {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) :
    ∀ x : ℝ, 0 ≤ x → ‖warburgProfile D ω j x‖ ≤ ‖j / ((D : ℂ) * warburgK D ω)‖ := by
  intro x hx
  unfold warburgProfile
  rw [norm_mul, Complex.norm_exp]
  have hre : (-warburgK D ω * (x : ℂ)).re = -((warburgK D ω).re * x) := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (warburgK_re_pos hD hω).le hx)))

/-- Zero derivative on `x ≥ 0` gives a constant on `x ≥ 0`. -/
private lemma const_of_hasDerivAt_zero (F : ℝ → ℂ) (hF : ∀ x : ℝ, 0 ≤ x → HasDerivAt F 0 x) :
    ∀ x : ℝ, 0 ≤ x → F x = F 0 := by
  intro x hx
  refine constant_of_has_deriv_right_zero (f := F) (a := 0) (b := x) ?_ ?_ x ⟨hx, le_rfl⟩
  · intro y hy
    exact (hF y hy.1).continuousAt.continuousWithinAt
  · intro y hy
    exact (hF y hy.1).hasDerivWithinAt

/-- Two-exponential decomposition of a solution of `c″ = k² c` on `x ≥ 0`. -/
private lemma two_exp_decomposition (k : ℂ) (hk : k ≠ 0) (c c1 c2 : ℝ → ℂ)
    (hc : ∀ x : ℝ, 0 ≤ x → HasDerivAt c (c1 x) x)
    (hc1 : ∀ x : ℝ, 0 ≤ x → HasDerivAt c1 (c2 x) x)
    (hODE : ∀ x : ℝ, 0 ≤ x → c2 x = k ^ 2 * c x) :
    ∀ x : ℝ, 0 ≤ x → c x = (k * c 0 - c1 0) / (2 * k) * cexp (-k * x) +
      (k * c 0 + c1 0) / (2 * k) * cexp (k * x) := by
  have hA' : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => (k * c y - c1 y) / (2 * k) * cexp (k * y)) 0 x := by
    intro x hx
    refine (((((hc x hx).const_mul k).fun_sub (hc1 x hx)).div_const (2 * k)).fun_mul
      (hasDerivAt_cexp_mul k x)).congr_deriv ?_
    rw [hODE x hx]
    ring
  have hB' : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => (k * c y + c1 y) / (2 * k) * cexp (-k * y)) 0 x := by
    intro x hx
    refine (((((hc x hx).const_mul k).fun_add (hc1 x hx)).div_const (2 * k)).fun_mul
      (hasDerivAt_cexp_mul (-k) x)).congr_deriv ?_
    rw [hODE x hx]
    ring
  intro x hx
  have hAx : (k * c x - c1 x) / (2 * k) * cexp (k * x) = (k * c 0 - c1 0) / (2 * k) := by
    simpa using const_of_hasDerivAt_zero _ hA' x hx
  have hBx : (k * c x + c1 x) / (2 * k) * cexp (-k * x) = (k * c 0 + c1 0) / (2 * k) := by
    simpa using const_of_hasDerivAt_zero _ hB' x hx
  have hE : cexp (k * x) * cexp (-k * x) = 1 := by
    rw [← Complex.exp_add, show k * (x : ℂ) + -k * x = 0 by ring, Complex.exp_zero]
  have hab : (k * c x - c1 x) / (2 * k) + (k * c x + c1 x) / (2 * k) = c x := by
    field_simp <;> ring
  linear_combination (cexp (-k * x)) * hAx + (cexp (k * x)) * hBx -
    ((k * c x - c1 x) / (2 * k) + (k * c x + c1 x) / (2 * k)) * hE - hab

/-- **Uniqueness.** A solution of the phasor diffusion equation on `x ≥ 0` with the surface flux
condition that stays bounded on `x ≥ 0` is the Warburg profile there. -/
theorem warburg_unique {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) (c c1 c2 : ℝ → ℂ)
    (hc : ∀ x : ℝ, 0 ≤ x → HasDerivAt c (c1 x) x)
    (hc1 : ∀ x : ℝ, 0 ≤ x → HasDerivAt c1 (c2 x) x)
    (hDiff : ∀ x : ℝ, 0 ≤ x → (D : ℂ) * c2 x = I * ω * c x)
    (hFlux : -(D : ℂ) * c1 0 = j)
    (hBdd : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → ‖c x‖ ≤ M) :
    ∀ x : ℝ, 0 ≤ x → c x = warburgProfile D ω j x := by
  obtain ⟨k, hkdef⟩ : ∃ k, k = warburgK D ω := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := hkdef ▸ warburgK_ne_zero hD hω
  have ha : 0 < k.re := hkdef ▸ warburgK_re_pos hD hω
  have hk2 : (D : ℂ) * k ^ 2 = I * ω := hkdef ▸ warburgK_sq hD hω
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hODE : ∀ x : ℝ, 0 ≤ x → c2 x = k ^ 2 * c x := by
    intro x hx
    have h := hDiff x hx
    rw [← hk2] at h
    have h' : (D : ℂ) * (c2 x - k ^ 2 * c x) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hD')
  have hdec := two_exp_decomposition k hk0 c c1 c2 hc hc1 hODE
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = (k * c 0 - c1 0) / (2 * k) := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = (k * c 0 + c1 0) / (2 * k) := ⟨_, rfl⟩
  rw [← hA0, ← hB0] at hdec
  obtain ⟨M, hM⟩ := hBdd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hBzero : B0 = 0 := by
    by_contra hB
    have hBn : 0 < ‖B0‖ := norm_pos_iff.mpr hB
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (M + ‖A0‖ + 1) / (‖B0‖ * k.re) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact div_nonneg (by linarith [norm_nonneg A0]) (mul_pos hBn ha).le
    have hdecx := hdec x hx0
    have hnA : ‖A0 * cexp (-k * x)‖ ≤ ‖A0‖ := by
      rw [norm_mul, Complex.norm_exp]
      have hre : (-k * (x : ℂ)).re = -(k.re * x) := by simp [Complex.mul_re]
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hx0)))
    have hnB : ‖B0 * cexp (k * x)‖ = ‖B0‖ * Real.exp (k.re * x) := by
      rw [norm_mul, Complex.norm_exp]
      have hre : (k * (x : ℂ)).re = k.re * x := by simp [Complex.mul_re]
      rw [hre]
    have hexp : k.re * x < Real.exp (k.re * x) := by
      linarith [Real.add_one_le_exp (k.re * x)]
    have hkx : ‖B0‖ * (k.re * x) = M + ‖A0‖ + 1 := by
      rw [hx]
      have hBne := hBn.ne'
      have hane := ha.ne'
      field_simp <;> ring
    have hle : ‖B0 * cexp (k * x)‖ ≤ ‖c x‖ + ‖A0 * cexp (-k * x)‖ := by
      have hsplit : B0 * cexp (k * x) = c x - A0 * cexp (-k * x) := by
        rw [hdecx]
        ring
      rw [hsplit]
      exact norm_sub_le _ _
    have hcx := hM x hx0
    have h1 : ‖B0‖ * (k.re * x) < ‖B0‖ * Real.exp (k.re * x) :=
      mul_lt_mul_of_pos_left hexp hBn
    linarith
  have hsum : k * c 0 + c1 0 = 0 := by
    have hBdef := hBzero
    rw [hB0] at hBdef
    rcases div_eq_zero_iff.mp hBdef with h | h
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero hk0)
  have hc1 : c1 0 = -(k * c 0) := by linear_combination hsum
  have hA0val : A0 = j / ((D : ℂ) * k) := by
    rw [hA0, ← hFlux, hc1]
    field_simp <;> ring
  intro x hx
  rw [hdec x hx, hBzero, hA0val]
  unfold warburgProfile
  rw [← hkdef]
  ring

/-- **Warburg impedance.** `c̃(0)/j̃ = 1/(D k) = (1 − i)/√(2 D ω)`. -/
theorem warburg_impedance {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    1 / ((D : ℂ) * warburgK D ω) = (1 - I) / (Real.sqrt (2 * D * ω) : ℂ) := by
  have hs0 : 0 < Real.sqrt (ω / (2 * D)) := Real.sqrt_pos.mpr (div_pos hω (mul_pos two_pos hD))
  have h2D : (0 : ℝ) ≤ 2 * D := by linarith
  have h2Ds : 2 * D * Real.sqrt (ω / (2 * D)) = Real.sqrt (2 * D * ω) := by
    calc 2 * D * Real.sqrt (ω / (2 * D))
        = Real.sqrt ((2 * D) ^ 2) * Real.sqrt (ω / (2 * D)) := by rw [Real.sqrt_sq h2D]
      _ = Real.sqrt ((2 * D) ^ 2 * (ω / (2 * D))) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (2 * D * ω) := by
          congr 1
          have hDne := hD.ne'
          field_simp <;> ring
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hk := warburgK_ne_zero hD hω
  have hden : ((2 * D * Real.sqrt (ω / (2 * D)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos two_pos hD) hs0).ne'
  rw [← h2Ds, div_eq_div_iff (mul_ne_zero hD' hk) hden]
  unfold warburgK
  push_cast
  linear_combination ((D : ℂ) * (Real.sqrt (ω / (2 * D)) : ℂ)) * Complex.I_sq

/-- **Warburg coefficient form.** With a real concentration-to-potential factor `β` (taken as
given), `β c̃(0)/j̃ = σ ω^{−1/2} (1 − i)` with `σ = β/√(2D)`. -/
theorem warburg_sigma_form {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (β : ℝ) {j : ℂ} (hj : j ≠ 0) :
    (β : ℂ) * (warburgProfile D ω j 0 / j) =
      ((β / Real.sqrt (2 * D) / Real.sqrt ω : ℝ) : ℂ) * (1 - I) := by
  have hp0 : warburgProfile D ω j 0 = j / ((D : ℂ) * warburgK D ω) := by
    simp [warburgProfile]
  have hratio : j / ((D : ℂ) * warburgK D ω) / j = 1 / ((D : ℂ) * warburgK D ω) := by
    rw [div_right_comm, div_self hj]
  rw [hp0, hratio, warburg_impedance hD hω,
    Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 2 * D) ω]
  push_cast
  ring

end Coelestis.Electrochemistry
