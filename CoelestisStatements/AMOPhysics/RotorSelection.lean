import CoelestisStatements.AdvancedQuantum.OpticalTheorem
import QM.AngularMomentum.SphericalHarmonics.Explicit

/-!
# AM-06 · Rotational selection rule `ΔJ = ±1` for a linear rotor (statement)

**Theory.** The rotational states of a rigid linear molecule are the spherical harmonics
`|JM⟩ = Y_J^M(θ, φ)`, with `θ` the angle between the molecular axis and the space-fixed `z` axis. A
permanent dipole moment `μ` along the axis couples to light polarized along `z` through
`μ_z = μ cos θ`, so the pure rotational (microwave) spectrum is governed by the matrix elements
`⟨J′M′| cos θ |JM⟩ = ∫₀^{2π} ∫₀^π conj(Y_{J′}^{M′}) cos θ Y_J^M sin θ dθ dφ`.
Writing `Y_J^M = N_{JM} P_J^M(cos θ) e^{iMφ}`, the integral factors into the azimuthal integral
`∫₀^{2π} e^{i(M−M′)φ} dφ = 2π δ_{MM′}` and the polar integral
`∫₋₁¹ P_{J′}^M(x) x P_J^M(x) dx`, which vanishes unless `J′ = J ± 1` (recurrence for `x P_J^M`
and orthogonality of the associated Legendre functions). Hence the selection rule: the matrix
element is zero unless `J′ = J ± 1` and `M′ = M`.

**Version stated here.**
* `P_J^M` is the associated Legendre function of the vendored lean_dft library
  (`ForMathlib.assocLegendre J M`, Rodrigues' formula, Condon–Shortley phase, `M : ℤ`, zero for
  `|M| > J`); for `M = 0` it is QA-05's Legendre polynomial `legendreP J`.
* `|JM⟩` is lean_dft's spherical harmonic `Ylm J M` evaluated at the point
  `(sin θ cos φ, sin θ sin φ, cos θ)` of the unit sphere (`rotorState`). lean_dft proves these are
  `L²(S²)`-orthonormal (`Ylm_orthonormal`) and equal `N_{JM} P_J^M(cos θ) e^{iMφ}` for `0 ≤ θ ≤ π`
  (`Ylm_spherical`); they are reused, not redefined. `Ylm J M = 0` for `|M| > J`.
* `cosMatrixElement J′ M′ J M` is the iterated integral above with `dΩ = sin θ dθ dφ`.
* AM-06.1: the `M = 0` polar integral `∫₋₁¹ P_{J′}(x) x P_J(x) dx = 0` unless `J′ = J ± 1`.
  AM-06.2: its nonzero value `∫₋₁¹ P_{J+1}(x) x P_J(x) dx = 2(J+1)/((2J+1)(2J+3))` (the case
  `J′ = J − 1` is the same integral with `J` lowered by one). AM-06.3: the polar integral for every
  `M`. AM-06.4: the azimuthal factor `∫₀^{2π} e^{i(M−M′)φ} dφ = 2π δ_{MM′}`. AM-06.5: the matrix
  element is `N_{J′M′} N_{JM}` times the polar integral times the azimuthal integral. AM-06.6:
  the selection rule `⟨J′M′| cos θ |JM⟩ = 0` unless `J′ = J ± 1` and `M′ = M`. AM-06.7: the allowed
  `M = 0` element `⟨J+1, 0| cos θ |J, 0⟩ = (J+1)/√((2J+1)(2J+3))`.

**Not covered here.** That the rigid-rotor Hamiltonian `L²/(2I)` has the `Y_J^M` as eigenfunctions
with energies `B J(J+1)` (VR-05); the other dipole components `sin θ e^{±iφ}` (`ΔM = ±1`) and the
nonzero values of the `M ≠ 0` matrix elements; the Wigner–Eckart and parity route (AM-05 imports
physlib's abstract `sl₂` triangle and parity rules, which are not connected to these integrals);
nonlinear (symmetric- or asymmetric-top) molecules, electronic or vibrational angular momentum,
nuclear spin statistics, Raman (`ΔJ = 0, ±2`) and higher-multipole transitions, intensities and
line strengths. The rule assumes a permanent dipole along the axis; a molecule without one
(homonuclear diatomic) has no pure rotational dipole spectrum at all.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/RotorSelection.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

open Polynomial intervalIntegral
open scoped Nat

namespace Coelestis.AMOPhysics

open Coelestis.AdvancedQuantum (legendreP)
open QM.AngularMomentum.SphericalHarmonics (Ylm sphRestrict sphPoint)

/-- **AM-06.1 · `M = 0` polar selection rule.** `∫₋₁¹ P_{J′}(x) x P_J(x) dx = 0` unless
`J′ = J + 1` or `J′ = J − 1`. -/
theorem integral_legendreP_mul_mul_legendreP (J J' : ℕ) (hup : J' ≠ J + 1) (hdown : J ≠ J' + 1) :
    ∫ x in (-1 : ℝ)..1, legendreP J' x * x * legendreP J x = 0 := sorry

/-- **AM-06.2 · Known value of the allowed `M = 0` polar integral.**
`∫₋₁¹ P_{J+1}(x) x P_J(x) dx = 2(J+1)/((2J+1)(2J+3))`. -/
theorem integral_legendreP_succ_mul_mul_legendreP (J : ℕ) :
    ∫ x in (-1 : ℝ)..1, legendreP (J + 1) x * x * legendreP J x =
      2 * (J + 1) / ((2 * J + 1) * (2 * J + 3)) := sorry

/-- **AM-06.3 · Polar selection rule for every `M`.** For the associated Legendre functions with
the same order `M`, `∫₋₁¹ P_{J′}^M(x) x P_J^M(x) dx = 0` unless `J′ = J ± 1`. -/
theorem integral_assocLegendre_mul_mul_assocLegendre (J J' : ℕ) (M : ℤ)
    (hup : J' ≠ J + 1) (hdown : J ≠ J' + 1) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M x * x * ForMathlib.assocLegendre J M x = 0 :=
  sorry

open Complex in
/-- **AM-06.4 · Azimuthal factor.** `∫₀^{2π} e^{i(M−M′)φ} dφ = 2π δ_{MM′}`. -/
theorem integral_exp_azimuthal (M M' : ℤ) :
    ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) =
      if M = M' then 2 * (Real.pi : ℂ) else 0 := sorry

/-- Rotor eigenfunction `⟨θ, φ | J M⟩ = Y_J^M(θ, φ)`: lean_dft's spherical harmonic `Ylm J M`
(Condon–Shortley phase, `L²(S²)`-normalized) at the unit vector with polar angle `θ` and
azimuth `φ`. -/
noncomputable def rotorState (J : ℕ) (M : ℤ) (θ ϕ : ℝ) : ℂ := sphRestrict (Ylm J M) (sphPoint θ ϕ)

/-- Dipole matrix element `⟨J′M′| cos θ |JM⟩ = ∫₀^{2π} ∫₀^π conj(Y_{J′}^{M′}) cos θ Y_J^M sin θ dθ dφ`
(the `z` component of a unit dipole along the rotor axis). -/
noncomputable def cosMatrixElement (J' : ℕ) (M' : ℤ) (J : ℕ) (M : ℤ) : ℂ :=
  ∫ ϕ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..Real.pi,
    starRingEnd ℂ (rotorState J' M' θ ϕ) * (Real.cos θ : ℂ) * rotorState J M θ ϕ * (Real.sin θ : ℂ)

/-- Normalization constant `N_{lm} = √((2l+1)/(4π) · (l−m)!/(l+m)!)` of `Y_l^m` in lean_dft's
`Ylm_spherical`. -/
noncomputable def ylmNorm (l : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
    ((Nat.factorial (l - m).toNat : ℝ) / (Nat.factorial (l + m).toNat : ℝ)))

open Complex in
/-- **AM-06.5 · Factorization of the matrix element.** For `|M| ≤ J` and `|M′| ≤ J′`,
`⟨J′M′| cos θ |JM⟩ = N_{J′M′} N_{JM} (∫₋₁¹ P_{J′}^{M′}(x) x P_J^M(x) dx) · ∫₀^{2π} e^{i(M−M′)φ} dφ`. -/
theorem cosMatrixElement_eq (J J' : ℕ) (M M' : ℤ) (hM : |M| ≤ (J : ℤ)) (hM' : |M'| ≤ (J' : ℤ)) :
    cosMatrixElement J' M' J M =
      ((ylmNorm J' M' * ylmNorm J M *
          ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * x * ForMathlib.assocLegendre J M x
        : ℝ) : ℂ) *
        ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) := sorry

/-- **AM-06.6 · Rotational selection rule.** For a linear rotor,
`⟨J′M′| cos θ |JM⟩ = 0` unless `J′ = J ± 1` and `M′ = M`. -/
theorem rotor_selection_rule (J J' : ℕ) (M M' : ℤ)
    (hsel : ¬ ((J' = J + 1 ∨ J = J' + 1) ∧ M' = M)) :
    cosMatrixElement J' M' J M = 0 := sorry

/-- **AM-06.7 · Allowed `M = 0` transition.**
`⟨J+1, 0| cos θ |J, 0⟩ = (J+1)/√((2J+1)(2J+3))`. -/
theorem cosMatrixElement_succ_zero (J : ℕ) :
    cosMatrixElement (J + 1) 0 J 0 =
      (((J + 1) / Real.sqrt ((2 * J + 1) * (2 * J + 3)) : ℝ) : ℂ) := sorry

end Coelestis.AMOPhysics
