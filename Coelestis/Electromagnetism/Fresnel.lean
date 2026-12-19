import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.CrossProduct
import Stoodfast.Fields.Optics.Fresnel

/-!
# EL-04 · Snell's law and the Fresnel equations from the boundary conditions (proof)

Proof of the statements in `CoelestisStatements/Electromagnetism/Fresnel.lean`, under the same names
and with the same definitions.

Proof sketch:
1. *Phase matching.* If `A e^{ipx} + B e^{iqx} = C e^{irx}` for every `x`, the function and its
   first two derivatives vanish at `x = 0`: `A + B = C`, `Ap + Bq = Cr`, `Ap² + Bq² = Cr²`.
   Eliminating `C` gives `(q − r)(q − p) B = 0`; with `A, B, C ≠ 0` either case forces `p = q = r`.
   With `p = k₀n₁ sin θᵢ`, `q = k₀n₁ sin θᵣ`, `r = k₀n₂ sin θₜ` this is the law of reflection and
   Snell's law; `sin` is injective on `[−π/2, π/2]`.
2. *Below the critical angle* `θₜ = arcsin (n₁ sin θᵢ / n₂)` has `cos θₜ = √(1 − (n₁ sin θᵢ/n₂)²) > 0`.
3. *Boundary equations.* Expanding the cross products, the tangential conditions are, for s
   polarization, `1 + r = t`, `n₁ cos θᵢ (1 − r) = n₂ cos θₜ t`, and for p polarization
   `cos θᵢ (1 − r) = cos θₜ t`, `n₁ (1 + r) = n₂ t` (using `sin² + cos² = 1`). A 2 × 2 linear
   system with determinant `n₁ cos θᵢ + n₂ cos θₜ` (s) or `n₂ cos θᵢ + n₁ cos θₜ` (p), solved by
   `field_simp`.
4. *Energy.* `(a − b)² + 4ab = (a + b)²` with `a = n₁ cos θᵢ`, `b = n₂ cos θₜ` (s) or
   `a = n₂ cos θᵢ`, `b = n₁ cos θₜ` (p).
5. *Stoodfast.* With `n₁ = 1` and Snell's law, `√(n² − sin² θ) = n cos θₜ`, so Stoodfast's dielectric
   limit `reflectance_dielectric` is the average of `r_s²` and `r_p²` (the p term after cancelling a
   factor `n`).

Catalogue id EL-04 (propositions EL-04.1 – EL-04.11).
-/

namespace Coelestis.Electromagnetism

open Complex

/-- The phase factor `e^{i k x}` of a plane wave along the interface: `k` is the tangential
component of its wavevector and `x` the position along the interface (in the plane of incidence). -/
noncomputable def interfacePhase (k x : ℝ) : ℂ := Complex.exp (I * k * x)

private lemma hasDerivAt_interfacePhase (c : ℂ) (k x : ℝ) :
    HasDerivAt (fun x : ℝ => c * interfacePhase k x) (c * (I * k) * interfacePhase k x) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul (I * (k : ℂ))).cexp.const_mul c
  convert h using 1
  · funext y; simp [interfacePhase, mul_assoc]
  · simp [interfacePhase]; ring

private lemma interfacePhase_deriv_eq {A B C : ℂ} {p q r : ℝ}
    (h : ∀ x : ℝ, A * interfacePhase p x + B * interfacePhase q x = C * interfacePhase r x) :
    ∀ x : ℝ, (A * (I * p)) * interfacePhase p x + (B * (I * q)) * interfacePhase q x =
      (C * (I * r)) * interfacePhase r x := by
  intro x
  have hF : (fun y : ℝ => A * interfacePhase p y + B * interfacePhase q y - C * interfacePhase r y)
      = fun _ => 0 := funext fun y => by rw [h y]; ring
  have hd := ((hasDerivAt_interfacePhase A p x).add (hasDerivAt_interfacePhase B q x)).sub
    (hasDerivAt_interfacePhase C r x)
  have hd' : HasDerivAt
      (fun y : ℝ => A * interfacePhase p y + B * interfacePhase q y - C * interfacePhase r y) 0 x := by
    rw [hF]; exact hasDerivAt_const x 0
  exact sub_eq_zero.mp (hd.unique hd')

/-- **Phase matching.** If incident, reflected and transmitted waves with nonzero amplitudes satisfy
a boundary condition `A e^{ipx} + B e^{iqx} = C e^{irx}` at every point `x` of the interface, their
tangential wavevector components are equal: `p = q = r`. -/
theorem phase_matching {A B C : ℂ} {p q r : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h : ∀ x : ℝ, A * interfacePhase p x + B * interfacePhase q x = C * interfacePhase r x) :
    p = q ∧ q = r := by
  have h1 := interfacePhase_deriv_eq h
  have h2 := interfacePhase_deriv_eq h1
  have e0 := h 0
  have e1 := h1 0
  have e2 := h2 0
  simp only [interfacePhase, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at e0 e1 e2
  have e1' : A * p + B * q = C * r := by
    have : I * (A * p + B * q - C * r) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h I_ne_zero
    · exact sub_eq_zero.mp h
  have e2' : A * p ^ 2 + B * q ^ 2 = C * r ^ 2 := by
    linear_combination -e2 + (A * p ^ 2 + B * q ^ 2 - C * r ^ 2) * I_sq
  have hkey : ((q : ℂ) - r) * (q - p) * B = 0 := by
    linear_combination (-(p : ℂ) - r) * e1' + e2' + ((p : ℂ) * r) * e0
  have hqr : ((q : ℂ) - r) * (q - p) = 0 := by
    rcases mul_eq_zero.mp hkey with h | h
    · exact h
    · exact absurd h hB
  have hqr' : (q - r) * (q - p) = 0 := by exact_mod_cast hqr
  rcases mul_eq_zero.mp hqr' with h | h
  · have hqr : q = r := sub_eq_zero.mp h
    subst hqr
    have : ((p : ℂ) - q) * A = 0 := by linear_combination e1' - (q : ℂ) * e0
    rcases mul_eq_zero.mp this with h | h
    · exact ⟨by exact_mod_cast sub_eq_zero.mp h, rfl⟩
    · exact absurd h hA
  · have hqp : q = p := sub_eq_zero.mp h
    subst hqp
    have : ((q : ℂ) - r) * C = 0 := by linear_combination e1' - (q : ℂ) * e0
    rcases mul_eq_zero.mp this with h | h
    · exact ⟨rfl, by exact_mod_cast sub_eq_zero.mp h⟩
    · exact absurd h hC

/-- **Snell's law and the law of reflection (sines).** Incident, reflected and transmitted plane
waves of vacuum wavenumber `k₀ ≠ 0` in media of indices `n₁ ≠ 0` and `n₂`, with angles `θᵢ`, `θᵣ`,
`θₜ` from the normal, have tangential wavevector components `k₀ n₁ sin θᵢ`, `k₀ n₁ sin θᵣ`,
`k₀ n₂ sin θₜ`. If their nonzero amplitudes satisfy a continuity condition at every point of the
interface, then `sin θᵣ = sin θᵢ` and `n₁ sin θᵢ = n₂ sin θₜ`. -/
theorem snell_law {k₀ n₁ n₂ θi θr θt : ℝ} {A B C : ℂ} (hk₀ : k₀ ≠ 0) (hn₁ : n₁ ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hbc : ∀ x : ℝ, A * interfacePhase (k₀ * n₁ * Real.sin θi) x +
      B * interfacePhase (k₀ * n₁ * Real.sin θr) x = C * interfacePhase (k₀ * n₂ * Real.sin θt) x) :
    Real.sin θr = Real.sin θi ∧ n₁ * Real.sin θi = n₂ * Real.sin θt := by
  obtain ⟨h1, h2⟩ := phase_matching hA hB hC hbc
  refine ⟨?_, ?_⟩
  · have := mul_left_cancel₀ (mul_ne_zero hk₀ hn₁) h1
    exact this.symm
  · have h3 : k₀ * (n₁ * Real.sin θi) = k₀ * (n₂ * Real.sin θt) := by
      rw [← mul_assoc, ← mul_assoc]; exact h1.trans h2
    exact mul_left_cancel₀ hk₀ h3

/-- **Law of reflection.** Under the hypotheses of `snell_law`, with incidence and reflection
angles in `[−π/2, π/2]`, the angle of reflection equals the angle of incidence. -/
theorem law_of_reflection {k₀ n₁ n₂ θi θr θt : ℝ} {A B C : ℂ} (hk₀ : k₀ ≠ 0) (hn₁ : n₁ ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hθi : θi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθr : θr ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hbc : ∀ x : ℝ, A * interfacePhase (k₀ * n₁ * Real.sin θi) x +
      B * interfacePhase (k₀ * n₁ * Real.sin θr) x = C * interfacePhase (k₀ * n₂ * Real.sin θt) x) :
    θr = θi :=
  Real.injOn_sin hθr hθi (snell_law hk₀ hn₁ hA hB hC hbc).1

/-- **Refraction angle below the critical angle.** If `|n₁ sin θᵢ| < n₂` (incidence below the
critical angle; the condition holds at every angle when `0 ≤ n₁ < n₂`), Snell's law has a real solution `θₜ` with
`cos θₜ > 0`: a transmitted wave travelling away from the interface. -/
theorem exists_refraction_angle {n₁ n₂ θi : ℝ} (hn₂ : 0 < n₂)
    (hcrit : |n₁ * Real.sin θi| < n₂) :
    ∃ θt : ℝ, n₁ * Real.sin θi = n₂ * Real.sin θt ∧ 0 < Real.cos θt := by
  set s := n₁ * Real.sin θi / n₂ with hs
  have habs : |s| < 1 := by
    rw [hs, abs_div, abs_of_pos hn₂, div_lt_one hn₂]; exact hcrit
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  refine ⟨Real.arcsin s, ?_, ?_⟩
  · rw [Real.sin_arcsin hlo.le hhi.le, hs]; field_simp
  · rw [Real.cos_arcsin]
    apply Real.sqrt_pos.mpr
    have : s ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith

/-- Wavevector (in units of the vacuum wavenumber `k₀ = ω/c`) of a wave in a medium of index `n`
travelling towards or away from the interface `z = 0` at angle `θ` to its normal `z`, in the plane
of incidence `xz`: `n (sin θ, 0, cos θ)`. Used for the incident and the transmitted wave. -/
noncomputable def forwardWavevector (n θ : ℝ) : Fin 3 → ℂ :=
  ![((n * Real.sin θ : ℝ) : ℂ), 0, ((n * Real.cos θ : ℝ) : ℂ)]

/-- Wavevector of the reflected wave: `n (sin θ, 0, −cos θ)`. -/
noncomputable def reflectedWavevector (n θ : ℝ) : Fin 3 → ℂ :=
  ![((n * Real.sin θ : ℝ) : ℂ), 0, -((n * Real.cos θ : ℝ) : ℂ)]

/-- Two vectors have equal components tangential to the interface `z = 0` (the `x` and `y`
components). -/
def TangentialEq (u v : Fin 3 → ℂ) : Prop := u 0 = v 0 ∧ u 1 = v 1

/-- The electromagnetic boundary conditions at the interface between two nonmagnetic media
(`μ = μ₀` on both sides) with no surface charges or currents, for the complex amplitudes at the
interface of incident (`kI`, `EI`), reflected (`kR`, `ER`) and transmitted (`kT`, `ET`) plane waves:
the tangential electric field and the tangential magnetic field `H = k × E / (μ₀ ω)` are continuous.
The common factor `1/(μ₀ ω)` (times `k₀`) is the same on both sides and is dropped. -/
def InterfaceConditions (kI kR kT EI ER ET : Fin 3 → ℂ) : Prop :=
  TangentialEq (EI + ER) ET ∧
    TangentialEq (crossProduct kI EI + crossProduct kR ER) (crossProduct kT ET)

/-- s (TE) polarization: the electric field is normal to the plane of incidence, `E ∥ y`. Incident
amplitude `1`, reflected amplitude `r`, transmitted amplitude `t`; incidence angle `θi` in the medium
of index `n₁`, transmission angle `θt` in the medium of index `n₂`. -/
def SPolarized (n₁ n₂ θi θt : ℝ) (r t : ℂ) : Prop :=
  InterfaceConditions (forwardWavevector n₁ θi) (reflectedWavevector n₁ θi) (forwardWavevector n₂ θt)
    ![0, 1, 0] ![0, r, 0] ![0, t, 0]

/-- p (TM) polarization: the electric field lies in the plane of incidence, perpendicular to its
wavevector, oriented so that the magnetic field of each wave points along `+y` for positive
amplitude: incident `(cos θi, 0, −sin θi)`, reflected `r (−cos θi, 0, −sin θi)`, transmitted
`t (cos θt, 0, −sin θt)` (the Born–Wolf / Hecht sign convention). -/
def PPolarized (n₁ n₂ θi θt : ℝ) (r t : ℂ) : Prop :=
  InterfaceConditions (forwardWavevector n₁ θi) (reflectedWavevector n₁ θi) (forwardWavevector n₂ θt)
    ![((Real.cos θi : ℝ) : ℂ), 0, -((Real.sin θi : ℝ) : ℂ)]
    ![-(r * ((Real.cos θi : ℝ) : ℂ)), 0, -(r * ((Real.sin θi : ℝ) : ℂ))]
    ![t * ((Real.cos θt : ℝ) : ℂ), 0, -(t * ((Real.sin θt : ℝ) : ℂ))]

/-- Fresnel amplitude reflection coefficient for s polarization,
`r_s = (n₁ cos θᵢ − n₂ cos θₜ)/(n₁ cos θᵢ + n₂ cos θₜ)`. -/
noncomputable def fresnelRs (n₁ n₂ θi θt : ℝ) : ℝ :=
  (n₁ * Real.cos θi - n₂ * Real.cos θt) / (n₁ * Real.cos θi + n₂ * Real.cos θt)

/-- Fresnel amplitude transmission coefficient for s polarization,
`t_s = 2 n₁ cos θᵢ/(n₁ cos θᵢ + n₂ cos θₜ)`. -/
noncomputable def fresnelTs (n₁ n₂ θi θt : ℝ) : ℝ :=
  2 * n₁ * Real.cos θi / (n₁ * Real.cos θi + n₂ * Real.cos θt)

/-- Fresnel amplitude reflection coefficient for p polarization,
`r_p = (n₂ cos θᵢ − n₁ cos θₜ)/(n₂ cos θᵢ + n₁ cos θₜ)`. -/
noncomputable def fresnelRp (n₁ n₂ θi θt : ℝ) : ℝ :=
  (n₂ * Real.cos θi - n₁ * Real.cos θt) / (n₂ * Real.cos θi + n₁ * Real.cos θt)

/-- Fresnel amplitude transmission coefficient for p polarization,
`t_p = 2 n₁ cos θᵢ/(n₂ cos θᵢ + n₁ cos θₜ)`. -/
noncomputable def fresnelTp (n₁ n₂ θi θt : ℝ) : ℝ :=
  2 * n₁ * Real.cos θi / (n₂ * Real.cos θi + n₁ * Real.cos θt)

/-- The factor converting `|t|²` into the transmittance (ratio of the normal components of the
transmitted and incident Poynting fluxes), `T = (n₂ cos θₜ)/(n₁ cos θᵢ) |t|²`. -/
noncomputable def transmittanceFactor (n₁ n₂ θi θt : ℝ) : ℝ :=
  n₂ * Real.cos θt / (n₁ * Real.cos θi)

private lemma sPolarized_iff_eqs (n₁ n₂ θi θt : ℝ) (r t : ℂ) :
    SPolarized n₁ n₂ θi θt r t ↔
      1 + r = t ∧ (n₁ * Real.cos θi : ℂ) * (1 - r) = (n₂ * Real.cos θt : ℂ) * t := by
  simp only [SPolarized, InterfaceConditions, TangentialEq, forwardWavevector,
    reflectedWavevector, cross_apply, Pi.add_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  intro _
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

private lemma pPolarized_iff_eqs (n₁ n₂ θi θt : ℝ) (r t : ℂ) :
    PPolarized n₁ n₂ θi θt r t ↔
      (Real.cos θi : ℂ) * (1 - r) = (Real.cos θt : ℂ) * t ∧ (n₁ : ℂ) * (1 + r) = (n₂ : ℂ) * t := by
  have hi : (Real.sin θi : ℂ) ^ 2 + (Real.cos θi : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θi
  have ht : (Real.sin θt : ℂ) ^ 2 + (Real.cos θt : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θt
  simp only [PPolarized, InterfaceConditions, TangentialEq, forwardWavevector,
    reflectedWavevector, cross_apply, Pi.add_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1,
      by linear_combination h2 - (n₁ * (1 + r) : ℂ) * hi + (n₂ * t : ℂ) * ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1,
      by linear_combination h2 + (n₁ * (1 + r) : ℂ) * hi - (n₂ * t : ℂ) * ht⟩

/-- **Fresnel equations, s polarization.** When `n₁ cos θᵢ + n₂ cos θₜ ≠ 0`, the boundary conditions
for an s-polarized wave hold exactly for `r = r_s`, `t = t_s`. -/
theorem sPolarized_iff {n₁ n₂ θi θt : ℝ} {r t : ℂ}
    (hden : n₁ * Real.cos θi + n₂ * Real.cos θt ≠ 0) :
    SPolarized n₁ n₂ θi θt r t ↔
      r = (fresnelRs n₁ n₂ θi θt : ℂ) ∧ t = (fresnelTs n₁ n₂ θi θt : ℂ) := by
  have hden' : (n₁ : ℂ) * (Real.cos θi : ℂ) + (n₂ : ℂ) * (Real.cos θt : ℂ) ≠ 0 := by
    exact_mod_cast hden
  rw [sPolarized_iff_eqs, fresnelRs, fresnelTs]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    have hr : r = (n₁ * Real.cos θi - n₂ * Real.cos θt) / (n₁ * Real.cos θi + n₂ * Real.cos θt) := by
      rw [eq_div_iff hden']; linear_combination -h2
    refine ⟨hr, ?_⟩
    rw [hr]; field_simp; ring
  · rintro ⟨hr, ht⟩
    subst hr ht
    constructor
    · field_simp; ring
    · field_simp; ring

/-- **Fresnel equations, p polarization.** When `n₂ cos θᵢ + n₁ cos θₜ ≠ 0`, the boundary conditions
for a p-polarized wave hold exactly for `r = r_p`, `t = t_p`. -/
theorem pPolarized_iff {n₁ n₂ θi θt : ℝ} {r t : ℂ}
    (hden : n₂ * Real.cos θi + n₁ * Real.cos θt ≠ 0) :
    PPolarized n₁ n₂ θi θt r t ↔
      r = (fresnelRp n₁ n₂ θi θt : ℂ) ∧ t = (fresnelTp n₁ n₂ θi θt : ℂ) := by
  have hden' : (n₂ : ℂ) * (Real.cos θi : ℂ) + (n₁ : ℂ) * (Real.cos θt : ℂ) ≠ 0 := by
    exact_mod_cast hden
  rw [pPolarized_iff_eqs, fresnelRp, fresnelTp]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  constructor
  · rintro ⟨h1, h2⟩
    have hr : r = (n₂ * Real.cos θi - n₁ * Real.cos θt) / (n₂ * Real.cos θi + n₁ * Real.cos θt) := by
      rw [eq_div_iff hden']
      linear_combination (Real.cos θt : ℂ) * h2 - (n₂ : ℂ) * h1
    have ht : t = 2 * n₁ * Real.cos θi / (n₂ * Real.cos θi + n₁ * Real.cos θt) := by
      rw [eq_div_iff hden']
      linear_combination -((n₁ : ℂ) * h1 + (Real.cos θi : ℂ) * h2)
    exact ⟨hr, ht⟩
  · rintro ⟨hr, ht⟩
    subst hr ht
    have hinv := mul_inv_cancel₀ hden'
    constructor
    · linear_combination (-(Real.cos θi : ℂ)) * hinv
    · linear_combination (-(n₁ : ℂ)) * hinv

/-- **Energy conservation, s polarization, coefficient form.** For real angles with `cos θᵢ > 0`
and `cos θₜ ≥ 0` (incidence below the critical angle, or exactly at it) and positive indices,
`R_s + T_s = r_s² + (n₂ cos θₜ)/(n₁ cos θᵢ) t_s² = 1`. -/
theorem fresnel_s_energy {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) :
    fresnelRs n₁ n₂ θi θt ^ 2 + transmittanceFactor n₁ n₂ θi θt * fresnelTs n₁ n₂ θi θt ^ 2 = 1 := by
  have ha : 0 < n₁ * Real.cos θi := mul_pos hn₁ hci
  have hb : 0 ≤ n₂ * Real.cos θt := mul_nonneg hn₂.le hct
  have hD : 0 < n₁ * Real.cos θi + n₂ * Real.cos θt := by linarith
  rw [fresnelRs, fresnelTs, transmittanceFactor]
  field_simp
  ring

/-- **Energy conservation, p polarization, coefficient form.** Under the same hypotheses,
`R_p + T_p = r_p² + (n₂ cos θₜ)/(n₁ cos θᵢ) t_p² = 1`. -/
theorem fresnel_p_energy {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) :
    fresnelRp n₁ n₂ θi θt ^ 2 + transmittanceFactor n₁ n₂ θi θt * fresnelTp n₁ n₂ θi θt ^ 2 = 1 := by
  have ha : 0 < n₂ * Real.cos θi := mul_pos hn₂ hci
  have hb : 0 ≤ n₁ * Real.cos θt := mul_nonneg hn₁.le hct
  have hD : 0 < n₂ * Real.cos θi + n₁ * Real.cos θt := by linarith
  have hn₁c : 0 < n₁ * Real.cos θi := mul_pos hn₁ hci
  rw [fresnelRp, fresnelTp, transmittanceFactor]
  field_simp
  ring

/-- **Energy conservation from the boundary conditions, s polarization.** Any amplitudes `r`, `t`
satisfying the s-polarized boundary conditions obey `|r|² + (n₂ cos θₜ)/(n₁ cos θᵢ) |t|² = 1`. -/
theorem sPolarized_energy {n₁ n₂ θi θt : ℝ} {r t : ℂ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) (hbc : SPolarized n₁ n₂ θi θt r t) :
    Complex.normSq r + transmittanceFactor n₁ n₂ θi θt * Complex.normSq t = 1 := by
  have hD : n₁ * Real.cos θi + n₂ * Real.cos θt ≠ 0 := by
    have := mul_pos hn₁ hci; have := mul_nonneg hn₂.le hct; positivity
  obtain ⟨hr, ht⟩ := (sPolarized_iff hD).mp hbc
  rw [hr, ht, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq]
  exact fresnel_s_energy hn₁ hn₂ hci hct

/-- **Energy conservation from the boundary conditions, p polarization.** Any amplitudes `r`, `t`
satisfying the p-polarized boundary conditions obey `|r|² + (n₂ cos θₜ)/(n₁ cos θᵢ) |t|² = 1`. -/
theorem pPolarized_energy {n₁ n₂ θi θt : ℝ} {r t : ℂ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) (hbc : PPolarized n₁ n₂ θi θt r t) :
    Complex.normSq r + transmittanceFactor n₁ n₂ θi θt * Complex.normSq t = 1 := by
  have hD : n₂ * Real.cos θi + n₁ * Real.cos θt ≠ 0 := by
    have := mul_pos hn₂ hci; have := mul_nonneg hn₁.le hct; positivity
  obtain ⟨hr, ht⟩ := (pPolarized_iff hD).mp hbc
  rw [hr, ht, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq]
  exact fresnel_p_energy hn₁ hn₂ hci hct

/-- **Agreement with Stoodfast's unpolarized reflectance.** For light incident from vacuum
(`n₁ = 1`) on a lossless dielectric of index `n` at angle `θ` (`cos θ > 0`), with the refraction
angle `θₜ` given by Snell's law `sin θ = n sin θₜ` and `cos θₜ > 0`, the unpolarized reflectance
`Stoodfast.Fields.Optics.Fresnel.reflectance n 0 θ` (Born–Wolf §14.2 formula at extinction
coefficient `k = 0`) equals `(r_s² + r_p²)/2`. -/
theorem stoodfast_reflectance_eq {n θ θt : ℝ} (hn : 0 < n) (hc : 0 < Real.cos θ)
    (hsnell : Real.sin θ = n * Real.sin θt) (hct : 0 < Real.cos θt) :
    Stoodfast.Fields.Optics.Fresnel.reflectance n 0 θ =
      (fresnelRs 1 n θ θt ^ 2 + fresnelRp 1 n θ θt ^ 2) / 2 := by
  have hpy : n ^ 2 - Real.sin θ ^ 2 = (n * Real.cos θt) ^ 2 := by
    rw [hsnell]; nlinarith [Real.sin_sq_add_cos_sq θt]
  have hs : Real.sin θ ^ 2 < n ^ 2 := by
    have : 0 < (n * Real.cos θt) ^ 2 := by positivity
    linarith
  have hsq : √(n ^ 2 - Real.sin θ ^ 2) = n * Real.cos θt := by
    rw [hpy, Real.sqrt_sq (by positivity)]
  rw [Stoodfast.Fields.Optics.Fresnel.reflectance_dielectric hn hc hs, hsq, fresnelRs, fresnelRp]
  congr 3
  · ring
  · rw [show n ^ 2 * Real.cos θ - n * Real.cos θt = n * (n * Real.cos θ - 1 * Real.cos θt) by ring,
      show n ^ 2 * Real.cos θ + n * Real.cos θt = n * (n * Real.cos θ + 1 * Real.cos θt) by ring,
      mul_div_mul_left _ _ hn.ne']

end Coelestis.Electromagnetism
