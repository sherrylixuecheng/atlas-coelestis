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
* AM-06.8–AM-06.10: the transverse components `sin θ e^{isφ}`, `s = ±1` (`sinExpMatrixElement`):
  the polar integral `∫₋₁¹ P_{J′}^{M±1}(x) √(1 − x²) P_J^M(x) dx` vanishes unless `J′ = J ± 1`, the
  matrix element factorizes, and `⟨J′M′| sin θ e^{isφ} |JM⟩ = 0` unless `J′ = J ± 1` and
  `M′ = M + s`. AM-06.11: `∫₋₁¹ P_{J+1}^k x P_J^k dx = 2 (J+k+1)! / ((J−k)! (2J+1)(2J+3))` for
  `0 ≤ k ≤ J`. AM-06.12: `⟨J+1, M| cos θ |J, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))` for every
  `|M| ≤ J`. AM-06.13, AM-06.14: the transverse polar integrals
  `∫₋₁¹ P_{J+1}^{k+1} √(1−x²) P_J^k = −2 (J+k+2)!/((J−k)! (2J+1)(2J+3))` and
  `∫₋₁¹ P_J^{k+1} √(1−x²) P_{J+1}^k = 2 (J+k+1)!/((J−k−1)! (2J+1)(2J+3))`. AM-06.15–AM-06.18: the four
  allowed transverse elements for every admissible `M` (values in the section docstring below).
  AM-06.19: the downward `⟨J, M| cos θ |J+1, M⟩`, equal to AM-06.12.
* AM-06.20–AM-06.24 (rigid-rotor spectrum, VR-05): `H = L²/(2I)` on polynomials in `x, y, z` with
  lean_dft's `L = −i r × ∇` scaled by `ħ`; `H p = ħ² J(J+1)/(2I) · p` on the degree-`J` harmonic
  polynomials `H_J` (AM-06.20) and on every `Y_J^M` (AM-06.21); `H_J` lies in that eigenspace and has
  dimension `2J + 1` (AM-06.22); the levels are distinct (AM-06.23); the `J → J+1` line has a nonzero
  `cos θ` element and energy `E_{J+1} − E_J = (J+1) ħ²/I` (AM-06.24).

**Not covered here.** That `L²/(2I)` has no other eigenvalues (completeness of the spherical
harmonics in `L²(S²)`, Fischer decomposition and Stone–Weierstrass) and its form as a differential
operator in `θ, φ` on the sphere; the Wigner–Eckart and parity route (AM-05 imports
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


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## AM-06.8–AM-06.24 · `ΔM = ±1` components, `M ≠ 0` values and the rotor spectrum

Appended 2026-12-25 by Claude Opus 5.5 medium (R-AM06-FL23-EA18). The transverse dipole
components `sin θ e^{±iφ}` (light polarized in the `xy` plane, `x ± i y` of a unit axial dipole)
have matrix elements that vanish unless `J′ = J ± 1` and `M′ = M ± 1` (AM-06.8–AM-06.10). The
allowed `cos θ` elements have, for every `|M| ≤ J`, the value
`⟨J+1, M| cos θ |J, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))` (AM-06.11 polar integral, AM-06.12
matrix element), in lean_dft's Condon–Shortley convention. The nonzero transverse elements are
`⟨J+1, M+1| sin θ e^{iφ} |J, M⟩ = −√((J+M+1)(J+M+2)/((2J+1)(2J+3)))`,
`⟨J, M+1| sin θ e^{iφ} |J+1, M⟩ = √((J+1−M)(J−M)/((2J+1)(2J+3)))`,
`⟨J+1, M−1| sin θ e^{−iφ} |J, M⟩ = √((J−M+1)(J−M+2)/((2J+1)(2J+3)))` and
`⟨J, M−1| sin θ e^{−iφ} |J+1, M⟩ = −√((J+M)(J+M+1)/((2J+1)(2J+3)))` (AM-06.13, AM-06.14 polar
integrals; AM-06.15–AM-06.18), and the downward `⟨J, M| cos θ |J+1, M⟩` equals the upward value
(AM-06.19). AM-06.20–AM-06.24 (VR-05): the rigid-rotor Hamiltonian `H = L²/(2I)`
(`rotorHamiltonian`, `L²` lean_dft's `L_x² + L_y² + L_z²` on polynomials, `ħ` explicit) has every
degree-`J` harmonic polynomial, in particular every `Y_J^M`, as eigenvector with
`E_J = ħ² J(J+1)/(2I)`; this level contains the `(2J+1)`-dimensional `H_J`; different `J` give
different energies; and the `J → J + 1` line has a nonzero dipole element and energy `(J+1) ħ²/I`.
-/

/-- Transverse dipole matrix element `⟨J′M′| sin θ e^{isφ} |JM⟩`
`= ∫₀^{2π} ∫₀^π conj(Y_{J′}^{M′}) sin θ e^{isφ} Y_J^M sin θ dθ dφ`; for `s = ±1` the factor
`sin θ e^{±iφ}` is the `x ± i y` component of a unit dipole along the rotor axis. -/
noncomputable def sinExpMatrixElement (s : ℤ) (J' : ℕ) (M' : ℤ) (J : ℕ) (M : ℤ) : ℂ :=
  ∫ ϕ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..Real.pi,
    starRingEnd ℂ (rotorState J' M' θ ϕ) *
      ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * ϕ)) *
        rotorState J M θ ϕ * (Real.sin θ : ℂ)

/-- **AM-06.8 · Polar selection rule for the transverse components.** For orders differing by
one, `M′ = M ± 1`, `∫₋₁¹ P_{J′}^{M′}(x) √(1 − x²) P_J^M(x) dx = 0` unless `J′ = J ± 1`. -/
theorem integral_assocLegendre_mul_sqrt_mul_assocLegendre (J J' : ℕ) (M M' : ℤ)
    (hM : M' = M + 1 ∨ M' = M - 1) (hup : J' ≠ J + 1) (hdown : J ≠ J' + 1) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
      ForMathlib.assocLegendre J M x = 0 := by
  sorry

open Complex in
/-- **AM-06.9 · Factorization of the transverse matrix element.** For `|M| ≤ J` and
`|M′| ≤ J′`, `⟨J′M′| sin θ e^{isφ} |JM⟩ = N_{J′M′} N_{JM} (∫₋₁¹ P_{J′}^{M′}(x) √(1 − x²) P_J^M(x) dx)
· ∫₀^{2π} e^{i(M+s−M′)φ} dφ`. -/
theorem sinExpMatrixElement_eq (s : ℤ) (J J' : ℕ) (M M' : ℤ) (hM : |M| ≤ (J : ℤ))
    (hM' : |M'| ≤ (J' : ℤ)) :
    sinExpMatrixElement s J' M' J M =
      ((ylmNorm J' M' * ylmNorm J M *
          ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
            ForMathlib.assocLegendre J M x
        : ℝ) : ℂ) *
        ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (I * ((M + s - M' : ℤ) : ℂ) * ϕ) := by
  sorry

/-- **AM-06.10 · Selection rule for the transverse components.** For `s = ±1`,
`⟨J′M′| sin θ e^{isφ} |JM⟩ = 0` unless `J′ = J ± 1` and `M′ = M + s`. -/
theorem rotor_sin_selection_rule (s : ℤ) (hs : s = 1 ∨ s = -1) (J J' : ℕ) (M M' : ℤ)
    (hsel : ¬ ((J' = J + 1 ∨ J = J' + 1) ∧ M' = M + s)) :
    sinExpMatrixElement s J' M' J M = 0 := by
  sorry

/-- **AM-06.11 · Known value of the allowed polar integral for every order.** For `k ≤ J`,
`∫₋₁¹ P_{J+1}^k(x) x P_J^k(x) dx = 2 (J+k+1)! / ((J−k)! (2J+1)(2J+3))`. -/
theorem integral_assocLegendre_succ_mul_mul_assocLegendre (J k : ℕ) (hk : k ≤ J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) (k : ℤ) x * x *
        ForMathlib.assocLegendre J (k : ℤ) x =
      2 * ((J + k + 1)! : ℝ) / (((J - k)! : ℝ) * ((2 * J + 1) * (2 * J + 3))) := by
  sorry

/-- **AM-06.12 · Allowed `ΔJ = +1` transition for every `M`.** For `|M| ≤ J`,
`⟨J+1, M| cos θ |J, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))` (lean_dft's Condon–Shortley phase;
for `M = 0` this is AM-06.7). -/
theorem cosMatrixElement_succ (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    cosMatrixElement (J + 1) M J M =
      ((Real.sqrt ((((J : ℝ) + 1) ^ 2 - (M : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) : ℝ) : ℂ) := by
  sorry

/-- **AM-06.13 · Transverse polar integral, order raised with `J`.** For `k ≤ J`,
`∫₋₁¹ P_{J+1}^{k+1}(x) √(1 − x²) P_J^k(x) dx = −2 (J+k+2)! / ((J−k)! (2J+1)(2J+3))`. -/
theorem integral_assocLegendre_succ_succ_mul_sqrt_mul_assocLegendre (J k : ℕ) (hk : k ≤ J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) ((k + 1 : ℕ) : ℤ) x *
        Real.sqrt (1 - x ^ 2) * ForMathlib.assocLegendre J (k : ℤ) x =
      -(2 * ((J + k + 2)! : ℝ) / (((J - k)! : ℝ) * ((2 * J + 1) * (2 * J + 3)))) := by
  sorry

/-- **AM-06.14 · Transverse polar integral, order lowered with `J`.** For `k + 1 ≤ J`,
`∫₋₁¹ P_J^{k+1}(x) √(1 − x²) P_{J+1}^k(x) dx = 2 (J+k+1)! / ((J−k−1)! (2J+1)(2J+3))`. -/
theorem integral_assocLegendre_mul_sqrt_mul_assocLegendre_succ (J k : ℕ) (hk : k + 1 ≤ J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J ((k + 1 : ℕ) : ℤ) x * Real.sqrt (1 - x ^ 2) *
        ForMathlib.assocLegendre (J + 1) (k : ℤ) x =
      2 * ((J + k + 1)! : ℝ) / (((J - k - 1)! : ℝ) * ((2 * J + 1) * (2 * J + 3))) := by
  sorry

/-- **AM-06.15 · Allowed `sin θ e^{iφ}` element, `J → J + 1`.** For `|M| ≤ J`,
`⟨J+1, M+1| sin θ e^{iφ} |J, M⟩ = −√((J+M+1)(J+M+2) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_succ_plus (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    sinExpMatrixElement 1 (J + 1) (M + 1) J M =
      ((-Real.sqrt ((((J : ℝ) + M + 1) * ((J : ℝ) + M + 2)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  sorry

/-- **AM-06.16 · Allowed `sin θ e^{iφ}` element, `J + 1 → J`.** For `|M + 1| ≤ J`,
`⟨J, M+1| sin θ e^{iφ} |J+1, M⟩ = √((J+1−M)(J−M) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_pred_plus (J : ℕ) (M : ℤ) (hM : |M + 1| ≤ (J : ℤ)) :
    sinExpMatrixElement 1 J (M + 1) (J + 1) M =
      ((Real.sqrt ((((J : ℝ) + 1 - M) * ((J : ℝ) - M)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  sorry

/-- **AM-06.17 · Allowed `sin θ e^{−iφ}` element, `J → J + 1`.** For `|M| ≤ J`,
`⟨J+1, M−1| sin θ e^{−iφ} |J, M⟩ = √((J−M+1)(J−M+2) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_succ_minus (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    sinExpMatrixElement (-1) (J + 1) (M - 1) J M =
      ((Real.sqrt ((((J : ℝ) - M + 1) * ((J : ℝ) - M + 2)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  sorry

/-- **AM-06.18 · Allowed `sin θ e^{−iφ}` element, `J + 1 → J`.** For `|M − 1| ≤ J`,
`⟨J, M−1| sin θ e^{−iφ} |J+1, M⟩ = −√((J+M)(J+M+1) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_pred_minus (J : ℕ) (M : ℤ) (hM : |M - 1| ≤ (J : ℤ)) :
    sinExpMatrixElement (-1) J (M - 1) (J + 1) M =
      ((-Real.sqrt ((((J : ℝ) + M) * ((J : ℝ) + M + 1)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  sorry

/-- **AM-06.19 · Downward `cos θ` element.** For `|M| ≤ J`,
`⟨J, M| cos θ |J+1, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))`, the same value as AM-06.12. -/
theorem cosMatrixElement_pred (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    cosMatrixElement J M (J + 1) M =
      ((Real.sqrt ((((J : ℝ) + 1) ^ 2 - (M : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) : ℝ) : ℂ) := by
  sorry

/-- Rigid-rotor Hamiltonian `H = L²/(2I) = (ħ²/(2I)) (L_x² + L_y² + L_z²)` on polynomials in
`x, y, z`, with `L_k` lean_dft's dimensionless orbital angular momentum `−i (r × ∇)_k`. -/
noncomputable def rotorHamiltonian (I ħ : ℝ) : Module.End ℂ QM.AngularMomentum.Poly3 :=
  ((ħ ^ 2 / (2 * I) : ℝ) : ℂ) •
    ((QM.AngularMomentum.Lx : Module.End ℂ QM.AngularMomentum.Poly3) * QM.AngularMomentum.Lx +
      (QM.AngularMomentum.Ly : Module.End ℂ QM.AngularMomentum.Poly3) * QM.AngularMomentum.Ly +
      (QM.AngularMomentum.Lz : Module.End ℂ QM.AngularMomentum.Poly3) * QM.AngularMomentum.Lz)

/-- **AM-06.20 · Rotor energy on `H_J`.** Every harmonic polynomial of degree `J` is an eigenvector
of `H = L²/(2I)` with eigenvalue `E_J = ħ² J(J+1)/(2I)`. -/
theorem rotorHamiltonian_harmonic (I ħ : ℝ) {J : ℕ} {p : QM.AngularMomentum.Poly3}
    (hp : p ∈ QM.AngularMomentum.harmonic J) :
    rotorHamiltonian I ħ p = ((ħ ^ 2 / (2 * I) * (J * (J + 1)) : ℝ) : ℂ) • p := by
  sorry

/-- **AM-06.21 · Rotor eigenstates.** `H Y_J^M = ħ² J(J+1)/(2I) · Y_J^M` for every `J`, `M`. -/
theorem rotorHamiltonian_Ylm (I ħ : ℝ) (J : ℕ) (M : ℤ) :
    rotorHamiltonian I ħ (Ylm J M) = ((ħ ^ 2 / (2 * I) * (J * (J + 1)) : ℝ) : ℂ) • Ylm J M := by
  sorry

/-- **AM-06.22 · Degeneracy `2J + 1`.** The level `E_J` contains the whole space `H_J` of
degree-`J` harmonic polynomials (spanned by the `Y_J^M`, `|M| ≤ J`), which has dimension `2J + 1`. -/
theorem rotor_level_degeneracy (I ħ : ℝ) (J : ℕ) :
    QM.AngularMomentum.harmonic J ≤
        Module.End.eigenspace (rotorHamiltonian I ħ) ((ħ ^ 2 / (2 * I) * (J * (J + 1)) : ℝ) : ℂ) ∧
      Module.finrank ℂ (QM.AngularMomentum.harmonic J) = 2 * J + 1 := by
  sorry

/-- **AM-06.23 · Distinct levels.** For `ħ ≠ 0` and `I ≠ 0` the energies `ħ² J(J+1)/(2I)` of
different `J` are different. -/
theorem rotor_energy_injective {I ħ : ℝ} (hI : I ≠ 0) (hħ : ħ ≠ 0) {J J' : ℕ}
    (h : ħ ^ 2 / (2 * I) * (J * (J + 1)) = ħ ^ 2 / (2 * I) * (J' * (J' + 1))) : J = J' := by
  sorry

/-- **AM-06.24 · Pure rotational absorption line `J → J + 1`.** For `|M| ≤ J`, the dipole element
`⟨J+1, M| cos θ |J, M⟩` is nonzero (AM-06.12) and the photon energy is
`E_{J+1} − E_J = (J+1) ħ²/I`; with the selection rule AM-06.6 these are the only `cos θ` lines. -/
theorem rotor_absorption_line (I ħ : ℝ) (hI : I ≠ 0) (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    cosMatrixElement (J + 1) M J M ≠ 0 ∧
      ħ ^ 2 / (2 * I) * (((J + 1 : ℕ) : ℝ) * ((J + 1 : ℕ) + 1)) -
          ħ ^ 2 / (2 * I) * ((J : ℝ) * (J + 1)) = (J + 1) * ħ ^ 2 / I := by
  sorry

end Coelestis.AMOPhysics
