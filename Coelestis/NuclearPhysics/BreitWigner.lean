import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# NP-06 · Breit–Wigner resonance formula (proof)

Proofs of the statements in `CoelestisStatements/NuclearPhysics/BreitWigner.lean`, under the
same names. Catalogue id NP-06.

**Theory.** Near an isolated resonance, the elastic S-matrix element of one partial wave has a
single pole at `E = E_r − iΓ/2` in the lower half plane:
`S(E) = e^{2iδ_bg} (E − E_r − iΓ/2) / (E − E_r + iΓ/2)`. It is unitary, `|S(E)| = 1`. Without
background (`δ_bg = 0`) write `S = e^{2iδ_r}`; then
`|1 − S|²/4 = sin² δ_r = (Γ²/4) / ((E − E_r)² + Γ²/4)`, the Lorentzian (Breit–Wigner) profile.
It reaches the unitarity limit `1` exactly at `E = E_r`, where `S(E_r) = −1`
(`δ_r` passes `π/2` mod `π`), and has half maximum exactly at `E = E_r ± Γ/2` (full width `Γ`).
Multiplying by `(π/k²)(2l+1)` gives `σ_l = (π/k²)(2l+1) Γ² / ((E − E_r)² + Γ²/4)`.

**Setting and assumptions.** Real energies `E`, `E_r`, a real background phase `δ_bg`, and a
total width `Γ > 0` (explicit hypothesis `hΓ`). The single-pole form of `S` is the model input
(an assumption-based setting); it is not derived from a Hamiltonian or from R-matrix theory.
The phase `δ_r` is any real number with `S = e^{2iδ_r}` (hypothesis `hδ`); it is defined only
mod `π`. The cross-section prefactor `(π/k²)(2l+1)` with wave number `k` and orbital angular
momentum `l` is a stated multiplier; spinless, distinguishable particles are assumed.

**Not covered here.** Interference with a nonzero background phase in the profile and cross
section (Fano shapes), multi-channel (inelastic) widths `Γ = Σ Γ_c` and the factor `Γ_a Γ_b`,
the spin statistical factor `g = (2J+1)/((2s₁+1)(2s₂+1))`, energy dependence of `Γ` and
penetrability factors, overlapping resonances, and the derivation of the pole form.

**Proof sketch.** Put `x = E − E_r`, `g = Γ/2 > 0`. The denominator `x + ig` has imaginary part
`g ≠ 0`, and numerator and denominator have the same squared modulus `x² + g²`; `|e^{2iδ_bg}| = 1`.
At `x = 0`, `S = −ig/(ig) = −1`. With `δ_bg = 0`, `1 − S = 2ig/(x + ig)`, so
`|1 − S|² = 4g²/(x² + g²)`. For `S = e^{2iδ}`, `|1 − e^{2iδ}|² = (1 − cos 2δ)² + sin² 2δ = 4 sin² δ`.
The profile claims are rational-function algebra: `g² ≤ x² + g²` with equality iff `x = 0`, and
`2g² = x² + g²` iff `(x − g)(x + g) = 0`.
-/

namespace Coelestis.NuclearPhysics

open Complex

/-- Single-pole elastic S-matrix element of one partial wave,
`S(E) = e^{2iδ_bg} (E − E_r − iΓ/2) / (E − E_r + iΓ/2)`, with background phase `δbg`,
resonance energy `Er` and total width `Γ`. -/
noncomputable def breitWignerS (δbg E Er Γ : ℝ) : ℂ :=
  Complex.exp (2 * δbg * I) * ((E - Er - Γ / 2 * I) / (E - Er + Γ / 2 * I))

/-- Lorentzian (Breit–Wigner) profile `(Γ²/4) / ((E − E_r)² + Γ²/4)`. -/
noncomputable def breitWignerProfile (E Er Γ : ℝ) : ℝ :=
  (Γ ^ 2 / 4) / ((E - Er) ^ 2 + Γ ^ 2 / 4)

/-- Elastic partial-wave cross section `(π/k²)(2l+1) |1 − S|²` of the purely resonant
(`δ_bg = 0`) S-matrix element; the prefactor `(π/k²)(2l+1)` is a stated multiplier. -/
noncomputable def breitWignerCrossSection (l : ℕ) (k E Er Γ : ℝ) : ℝ :=
  Real.pi / k ^ 2 * (2 * l + 1) * ‖1 - breitWignerS 0 E Er Γ‖ ^ 2

private theorem denom_ne_zero {x g : ℝ} (hg : 0 < g) : ((x : ℂ) + g * I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hg.ne' this

private theorem normSq_pole (x g : ℝ) : Complex.normSq ((x : ℂ) + g * I) = x ^ 2 + g ^ 2 := by
  simp [Complex.normSq_apply]; ring

private theorem normSq_pole' (x g : ℝ) : Complex.normSq ((x : ℂ) - g * I) = x ^ 2 + g ^ 2 := by
  simp [Complex.normSq_apply]; ring

private theorem cast_form (E Er Γ : ℝ) :
    ((E : ℂ) - Er + Γ / 2 * I) = (((E - Er : ℝ)) : ℂ) + ((Γ / 2 : ℝ) : ℂ) * I := by
  push_cast; ring

private theorem cast_form' (E Er Γ : ℝ) :
    ((E : ℂ) - Er - Γ / 2 * I) = (((E - Er : ℝ)) : ℂ) - ((Γ / 2 : ℝ) : ℂ) * I := by
  push_cast; ring

/-- **Unitarity.** For `Γ > 0` the single-pole S-matrix element has modulus one at every real
energy, for any background phase. -/
theorem breitWignerS_norm (δbg E Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖breitWignerS δbg E Er Γ‖ = 1 := by
  have hg : 0 < Γ / 2 := by linarith
  have hd := denom_ne_zero (x := E - Er) hg
  rw [breitWignerS, cast_form, cast_form', norm_mul, norm_div, Complex.norm_exp]
  have hre : (2 * (δbg : ℂ) * I).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hd)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, normSq_pole, normSq_pole']

/-- **Phase passes π/2.** With no background phase, `S(E_r) = −1`, i.e. `e^{2iδ_r} = −1`. -/
theorem breitWignerS_resonance (Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerS 0 Er Er Γ = -1 := by
  have hg : (Γ : ℂ) / 2 * I ≠ 0 := by
    have : (Γ : ℂ) ≠ 0 := by exact_mod_cast hΓ.ne'
    simp [this, Complex.I_ne_zero]
  rw [breitWignerS]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, sub_self,
    zero_sub, zero_add]
  rw [neg_div, div_self hg]

/-- **Lorentzian.** The resonant partial-wave quantity `|1 − S|²/4` equals the Breit–Wigner
profile. -/
theorem one_sub_breitWignerS_normSq (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖1 - breitWignerS 0 E Er Γ‖ ^ 2 / 4 = breitWignerProfile E Er Γ := by
  have hg : 0 < Γ / 2 := by linarith
  have hd := denom_ne_zero (x := E - Er) hg
  have hS : 1 - breitWignerS 0 E Er Γ =
      (2 * ((Γ / 2 : ℝ) : ℂ) * I) / ((((E - Er : ℝ)) : ℂ) + ((Γ / 2 : ℝ) : ℂ) * I) := by
    rw [breitWignerS, cast_form, cast_form']
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    field_simp
    ring
  rw [hS, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, normSq_pole, breitWignerProfile]
  have : Complex.normSq (2 * ((Γ / 2 : ℝ) : ℂ) * I) = Γ ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [this]
  have hpos : 0 < (E - Er) ^ 2 + (Γ / 2) ^ 2 := by positivity
  field_simp
  ring

private theorem norm_one_sub_exp_sq (δ : ℝ) :
    ‖1 - Complex.exp (2 * δ * I)‖ ^ 2 = 4 * Real.sin δ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h2 : (2 * (δ : ℂ) * I) = ((2 * δ : ℝ) : ℂ) * I := by push_cast; ring
  rw [h2]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq δ
  nlinarith [this]

/-- **Breit–Wigner formula for the phase shift.** If `S = e^{2iδ_r}` then
`sin² δ_r = (Γ²/4) / ((E − E_r)² + Γ²/4)`. -/
theorem sin_sq_resonantPhase_eq_profile (δr E Er Γ : ℝ) (hΓ : 0 < Γ)
    (hδ : breitWignerS 0 E Er Γ = Complex.exp (2 * δr * I)) :
    Real.sin δr ^ 2 = breitWignerProfile E Er Γ := by
  rw [← one_sub_breitWignerS_normSq E Er Γ hΓ, hδ, norm_one_sub_exp_sq]
  ring

/-- **Unitarity limit.** The profile never exceeds one. -/
theorem breitWignerProfile_le_one (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerProfile E Er Γ ≤ 1 := by
  rw [breitWignerProfile, div_le_one (by positivity)]
  nlinarith [sq_nonneg (E - Er)]

/-- The unitarity limit is reached exactly at the resonance energy. -/
theorem breitWignerProfile_eq_one_iff (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerProfile E Er Γ = 1 ↔ E = Er := by
  have hpos : 0 < (E - Er) ^ 2 + Γ ^ 2 / 4 := by positivity
  rw [breitWignerProfile, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro h
    have : (E - Er) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; subst h; ring

/-- **Full width at half maximum.** The profile equals `1/2` exactly at `E = E_r ± Γ/2`. -/
theorem breitWignerProfile_eq_half_iff (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerProfile E Er Γ = 1 / 2 ↔ E = Er + Γ / 2 ∨ E = Er - Γ / 2 := by
  have hpos : 0 < (E - Er) ^ 2 + Γ ^ 2 / 4 := by positivity
  rw [breitWignerProfile, div_eq_iff hpos.ne']
  constructor
  · intro h
    have : (E - Er - Γ / 2) * (E - Er + Γ / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> ring

/-- **Breit–Wigner cross section.**
`σ_l(E) = (π/k²)(2l+1) Γ² / ((E − E_r)² + Γ²/4)`. -/
theorem breitWignerCrossSection_eq (l : ℕ) (k E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerCrossSection l k E Er Γ =
      Real.pi / k ^ 2 * (2 * l + 1) * (Γ ^ 2 / ((E - Er) ^ 2 + Γ ^ 2 / 4)) := by
  have h := one_sub_breitWignerS_normSq E Er Γ hΓ
  rw [breitWignerCrossSection]
  have : ‖1 - breitWignerS 0 E Er Γ‖ ^ 2 = 4 * breitWignerProfile E Er Γ := by linarith
  rw [this, breitWignerProfile]
  ring

end Coelestis.NuclearPhysics
