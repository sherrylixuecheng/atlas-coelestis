import Coelestis.NuclearPhysics.BreitWigner
import Mathlib.Tactic

/-!
# NP-06 · The one-pole elastic profile with a background phase

For `S(E) = e^{2iδ} (E − E_r − iΓ/2)/(E − E_r + iΓ/2)` the elastic quantity `|1 − S|²/4` equals
`((E − E_r) sin δ − (Γ/2) cos δ)² / ((E − E_r)² + Γ²/4)`. At `E = E_r` its value is `cos² δ`, so it
is the Lorentzian `breitWignerProfile` at every energy exactly when `sin δ = 0`. If `sin δ ≠ 0` it
vanishes at `E = E_r + (Γ/2) cos δ / sin δ`, so it is not a Lorentzian of any centre and width.

Assumptions: `Γ > 0`, real energies, one isolated pole, constant background phase `δ`.
Not covered: energy-dependent widths or backgrounds, inelastic channels.

Proof sketch: write `e^{2iδ}` with `cos δ`, `sin δ` and clear the denominator.

Catalogue id: NP-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex

private theorem exp_two_phase (δ : ℝ) :
    Complex.exp (2 * δ * I) =
      ((Real.cos δ ^ 2 - Real.sin δ ^ 2 : ℝ) : ℂ) +
        ((2 * Real.sin δ * Real.cos δ : ℝ) : ℂ) * I := by
  have h : (2 * (δ : ℂ) * I) = ((2 * δ : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul',
    Real.sin_two_mul]

/-- The elastic profile for an arbitrary constant background phase. -/
theorem breitWigner_background_profile (δ E Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖1 - breitWignerS δ E Er Γ‖ ^ 2 / 4 =
      ((E - Er) * Real.sin δ - Γ / 2 * Real.cos δ) ^ 2 / ((E - Er) ^ 2 + Γ ^ 2 / 4) := by
  set s := Real.sin δ with hs
  set c := Real.cos δ with hc
  set x := E - Er with hx
  set a := x * s - Γ / 2 * c with ha
  have hDen : (x : ℂ) + ((Γ / 2 : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    have hHalf : Γ / 2 = 0 := by simpa using hIm
    linarith
  have hUnit : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq δ
  have hNum : (E : ℂ) - Er - Γ / 2 * I = (x : ℂ) - ((Γ / 2 : ℝ) : ℂ) * I := by
    rw [hx]; push_cast; ring
  have hDen' : (E : ℂ) - Er + Γ / 2 * I = (x : ℂ) + ((Γ / 2 : ℝ) : ℂ) * I := by
    rw [hx]; push_cast; ring
  have hForm : 1 - breitWignerS δ E Er Γ =
      (((2 * s * a : ℝ) : ℂ) + ((-(2 * c * a) : ℝ) : ℂ) * I) /
        ((x : ℂ) + ((Γ / 2 : ℝ) : ℂ) * I) := by
    have hMul (p q d : ℂ) (hd : d ≠ 0) : p * (q / d) * d = p * q := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hd]
    rw [breitWignerS, exp_two_phase, ← hs, ← hc, hNum, hDen', eq_div_iff hDen, sub_mul, one_mul,
      hMul _ _ _ hDen, ha]
    push_cast
    linear_combination (-((x : ℂ) + (Γ : ℂ) / 2 * I)) * hUnit +
      (2 * (s : ℂ) * (c : ℂ) * ((Γ : ℂ) / 2)) * Complex.I_sq
  have hReal : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hTop : Complex.normSq (((2 * s * a : ℝ) : ℂ) + ((-(2 * c * a) : ℝ) : ℂ) * I) =
      4 * a ^ 2 := by
    rw [Complex.normSq_add_mul_I]
    linear_combination (4 * a ^ 2) * hReal
  have hBottom : Complex.normSq ((x : ℂ) + ((Γ / 2 : ℝ) : ℂ) * I) = x ^ 2 + Γ ^ 2 / 4 := by
    rw [Complex.normSq_add_mul_I]
    ring
  rw [hForm, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, hTop, hBottom]
  ring

/-- At the pole energy the elastic quantity is `cos² δ`. -/
theorem breitWigner_background_at_resonance (δ Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖1 - breitWignerS δ Er Er Γ‖ ^ 2 / 4 = Real.cos δ ^ 2 := by
  rw [breitWigner_background_profile δ Er Er Γ hΓ]
  have hTop : ((Er - Er) * Real.sin δ - Γ / 2 * Real.cos δ) ^ 2 =
      Real.cos δ ^ 2 * (Γ ^ 2 / 4) := by ring
  have hBottom : (Er - Er) ^ 2 + Γ ^ 2 / 4 = Γ ^ 2 / 4 := by ring
  have hNe : Γ ^ 2 / 4 ≠ 0 := by positivity
  rw [hTop, hBottom, mul_div_assoc, div_self hNe, mul_one]

/-- The Lorentzian profile holds at all energies exactly when the background phase is a multiple
of `π`, written as `sin δ = 0`. -/
theorem breitWigner_lorentzian_iff_sin_eq_zero (δ Er Γ : ℝ) (hΓ : 0 < Γ) :
    (∀ E, ‖1 - breitWignerS δ E Er Γ‖ ^ 2 / 4 = breitWignerProfile E Er Γ) ↔
      Real.sin δ = 0 := by
  have hUnit := Real.sin_sq_add_cos_sq δ
  constructor
  · intro h
    have hAt := h Er
    rw [breitWigner_background_at_resonance δ Er Γ hΓ,
      (breitWignerProfile_eq_one_iff Er Er Γ hΓ).mpr rfl] at hAt
    have hSq : Real.sin δ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hSq
  · intro hSin E
    have hCos : Real.cos δ ^ 2 = 1 := by
      rw [hSin] at hUnit
      linarith
    rw [breitWigner_background_profile δ E Er Γ hΓ, breitWignerProfile, hSin]
    congr 1
    linear_combination (Γ ^ 2 / 4) * hCos

/-- With `sin δ ≠ 0` the elastic quantity has an exact zero at a finite energy. -/
theorem breitWigner_background_zero (δ Er Γ : ℝ) (hΓ : 0 < Γ) (hSin : Real.sin δ ≠ 0) :
    ‖1 - breitWignerS δ (Er + Γ / 2 * (Real.cos δ / Real.sin δ)) Er Γ‖ ^ 2 / 4 = 0 := by
  rw [breitWigner_background_profile δ _ Er Γ hΓ]
  have h : (Er + Γ / 2 * (Real.cos δ / Real.sin δ) - Er) * Real.sin δ - Γ / 2 * Real.cos δ = 0 := by
    linear_combination (Γ / 2) * (div_mul_cancel₀ (Real.cos δ) hSin)
  rw [h]
  simp

/-- Counterexample to dropping `δ_bg = 0`: no centre and positive width give a Lorentzian. -/
theorem breitWigner_background_not_lorentzian (δ Er Γ : ℝ) (hΓ : 0 < Γ) (hSin : Real.sin δ ≠ 0) :
    ¬ ∃ Er' Γ' : ℝ, 0 < Γ' ∧
      ∀ E, ‖1 - breitWignerS δ E Er Γ‖ ^ 2 / 4 = breitWignerProfile E Er' Γ' := by
  rintro ⟨Er', Γ', hΓ', h⟩
  have hZero := h (Er + Γ / 2 * (Real.cos δ / Real.sin δ))
  rw [breitWigner_background_zero δ Er Γ hΓ hSin] at hZero
  have hPos : 0 < breitWignerProfile (Er + Γ / 2 * (Real.cos δ / Real.sin δ)) Er' Γ' := by
    unfold breitWignerProfile
    positivity
  exact hPos.ne hZero

end Coelestis.NuclearPhysics
