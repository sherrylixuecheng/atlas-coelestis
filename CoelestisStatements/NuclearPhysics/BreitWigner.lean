import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# NP-06 · Breit–Wigner resonance formula (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/BreitWigner.lean` under the same names.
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

/-- **Unitarity.** For `Γ > 0` the single-pole S-matrix element has modulus one at every real
energy, for any background phase. -/
theorem breitWignerS_norm (δbg E Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖breitWignerS δbg E Er Γ‖ = 1 := by
  sorry

/-- **Phase passes π/2.** With no background phase, `S(E_r) = −1`, i.e. `e^{2iδ_r} = −1`. -/
theorem breitWignerS_resonance (Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerS 0 Er Er Γ = -1 := by
  sorry

/-- **Lorentzian.** The resonant partial-wave quantity `|1 − S|²/4` equals the Breit–Wigner
profile. -/
theorem one_sub_breitWignerS_normSq (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    ‖1 - breitWignerS 0 E Er Γ‖ ^ 2 / 4 = breitWignerProfile E Er Γ := by
  sorry

/-- **Breit–Wigner formula for the phase shift.** If `S = e^{2iδ_r}` then
`sin² δ_r = (Γ²/4) / ((E − E_r)² + Γ²/4)`. -/
theorem sin_sq_resonantPhase_eq_profile (δr E Er Γ : ℝ) (hΓ : 0 < Γ)
    (hδ : breitWignerS 0 E Er Γ = Complex.exp (2 * δr * I)) :
    Real.sin δr ^ 2 = breitWignerProfile E Er Γ := by
  sorry

/-- **Unitarity limit.** The profile never exceeds one. -/
theorem breitWignerProfile_le_one (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerProfile E Er Γ ≤ 1 := by
  sorry

/-- The unitarity limit is reached exactly at the resonance energy. -/
theorem breitWignerProfile_eq_one_iff (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerProfile E Er Γ = 1 ↔ E = Er := by
  sorry

/-- **Full width at half maximum.** The profile equals `1/2` exactly at `E = E_r ± Γ/2`. -/
theorem breitWignerProfile_eq_half_iff (E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerProfile E Er Γ = 1 / 2 ↔ E = Er + Γ / 2 ∨ E = Er - Γ / 2 := by
  sorry

/-- **Breit–Wigner cross section.**
`σ_l(E) = (π/k²)(2l+1) Γ² / ((E − E_r)² + Γ²/4)`. -/
theorem breitWignerCrossSection_eq (l : ℕ) (k E Er Γ : ℝ) (hΓ : 0 < Γ) :
    breitWignerCrossSection l k E Er Γ =
      Real.pi / k ^ 2 * (2 * l + 1) * (Γ ^ 2 / ((E - Er) ^ 2 + Γ ^ 2 / 4)) := by
  sorry

end Coelestis.NuclearPhysics
