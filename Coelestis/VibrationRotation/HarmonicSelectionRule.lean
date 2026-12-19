import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Eigenfunction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Harmonic vibrational selection rule Δv = ±1

One vibrational normal coordinate `x` is modelled by Physlib's one-dimensional quantum harmonic
oscillator `Q` (mass `Q.m > 0`, angular frequency `Q.ω > 0`, Physlib's `ℏ`), with normalized
eigenfunctions `ψ_v = Q.eigenfunction v`, built from the physicists' Hermite polynomials,
and characteristic length `ξ = √(ℏ / (m ω))`.

The coordinate matrix element is `⟨v′|x|v⟩ = ∫ conj (ψ_{v′} x) · x · ψ_v x dx`. The headline
`positionMatrixElement_eq` gives it explicitly:

  `⟨v′|x|v⟩ = ξ (√((v + 1) / 2) δ_{v′, v+1} + √(v / 2) δ_{v′+1, v})`,

with `ξ = √(ℏ / (m ω))` in Physlib's units (Physlib's constant `ℏ`, the oscillator's `m`, `ω`)
and eigenfunctions normalized to one in `L²(ℝ)` with positive leading Hermite coefficient, so all
nonzero elements are positive. This is the Lebesgue-integral form of `x = ξ (a + a†) / √2`.
Hence `⟨v′|x|v⟩ ≠ 0` iff `|v′ − v| = 1` (`positionMatrixElement_ne_zero_iff`). For a dipole
component linear in the coordinate, `μ(x) = μ₀ + μ₁ x` with `μ₁ ≠ 0` (electrical harmonicity),
a transition `v → v′ ≠ v` has a nonzero dipole matrix element exactly when `v′ = v ± 1`
(`dipoleMatrixElement_ne_zero_iff`): the harmonic infrared selection rule.

Version: Schrödinger-representation version on `L²(ℝ)` with Physlib's explicit eigenfunctions.
The real-valued dipole coefficients `μ₀, μ₁` and the mechanical and electrical harmonic
approximations are explicit inputs.

Proof sketch: the three-term recurrence `H_{n+1}(y) = 2 y H_n(y) − 2 n H_{n−1}(y)`
(`physHermite_succ_apply'`) and the normalization constants give pointwise
`x ψ_n = ξ (√((n+1)/2) ψ_{n+1} + √(n/2) ψ_{n−1})`; integrating against `ψ_m` and using
Physlib's orthonormality `eigenfunction_orthonormal` gives the matrix elements. The dipole
element is `μ₀ δ_{mn} + μ₁ ⟨m|x|n⟩`.

Not covered: anharmonic potentials (Morse, VR-04) and overtones, nonlinear dipole functions,
several coupled modes, Raman (polarizability) rules, rotational structure (AM-06),
intensities beyond the matrix element, and the abstract ladder-operator version.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open MeasureTheory

/-- Coordinate matrix element `⟨m|x|n⟩ = ∫ conj (ψ_m x) · x · ψ_n x dx` between oscillator
eigenfunctions. -/
noncomputable def positionMatrixElement
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction m x) * ((x : ℂ) * Q.eigenfunction n x)

/-- Matrix element `⟨m|μ₀ + μ₁ x|n⟩` of a dipole component linear in the coordinate. -/
noncomputable def dipoleMatrixElement
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (μ₀ μ₁ : ℝ) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction m x) *
    (((μ₀ + μ₁ * x : ℝ) : ℂ) * Q.eigenfunction n x)

open QuantumMechanics.OneDimension Nat Polynomial

/-- The eigenfunction as the cast of a real function. -/
private lemma eigenfunction_eq_ofReal (Q : HarmonicOscillator) (n : ℕ) (x : ℝ) :
    Q.eigenfunction n x = ((1 / √(2 ^ n * (n ! : ℝ)) * (1 / √(√Real.pi * Q.ξ)) *
      physHermite n (x / Q.ξ) * Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℝ) : ℂ) := by
  simp only [HarmonicOscillator.eigenfunction]
  push_cast
  ring

/-- Normalization step up: `2 √((n+1)/2) c_{n+1} = c_n`, `c_k = 1/√(2^k k!)`. -/
private lemma coeff_up (n : ℕ) :
    √(((n : ℝ) + 1) / 2) * (1 / √(2 ^ (n + 1) * ((n + 1) ! : ℝ))) * 2 =
      1 / √(2 ^ n * (n ! : ℝ)) := by
  have hF : (0 : ℝ) < n ! := by exact_mod_cast factorial_pos n
  have hSq : (√(((n : ℝ) + 1) / 2) * (1 / √(2 ^ (n + 1) * ((n + 1) ! : ℝ))) * 2) ^ 2 =
      (1 / √(2 ^ n * (n ! : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast [factorial_succ, pow_succ]
    field_simp
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hSq

/-- Normalization step down: `√(n/2) c_{n-1} = n c_n`. -/
private lemma coeff_down (n : ℕ) :
    √((n : ℝ) / 2) * (1 / √(2 ^ (n - 1) * ((n - 1) ! : ℝ))) =
      n * (1 / √(2 ^ n * (n ! : ℝ))) := by
  rcases n with _ | k
  · simp
  · have hF : (0 : ℝ) < k ! := by exact_mod_cast factorial_pos k
    simp only [Nat.add_sub_cancel]
    have hSq : (√(((k + 1 : ℕ) : ℝ) / 2) * (1 / √(2 ^ k * (k ! : ℝ)))) ^ 2 =
        (((k + 1 : ℕ) : ℝ) * (1 / √(2 ^ (k + 1) * ((k + 1) ! : ℝ)))) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast [factorial_succ, pow_succ]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hSq

/-- Pointwise three-term identity `x ψ_n = ξ (√((n+1)/2) ψ_{n+1} + √(n/2) ψ_{n−1})`. -/
private lemma x_mul_eigenfunction (Q : HarmonicOscillator) (n : ℕ) (x : ℝ) :
    (x : ℂ) * Q.eigenfunction n x =
      ((Q.ξ * √(((n : ℝ) + 1) / 2) : ℝ) : ℂ) * Q.eigenfunction (n + 1) x +
        ((Q.ξ * √((n : ℝ) / 2) : ℝ) : ℂ) * Q.eigenfunction (n - 1) x := by
  rw [eigenfunction_eq_ofReal, eigenfunction_eq_ofReal, eigenfunction_eq_ofReal]
  have hξ : Q.ξ ≠ 0 := Q.ξ_ne_zero
  set y := x / Q.ξ with hy
  have hx : x = Q.ξ * y := by rw [hy]; field_simp
  have hRec := physHermite_succ_apply' n y
  have hUp := coeff_up n
  have hDown := coeff_down n
  set K := 1 / √(√Real.pi * Q.ξ)
  set E := Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2))
  set Hn := (physHermite n : ℝ → ℝ) y
  set Hm := (physHermite (n - 1) : ℝ → ℝ) y
  set Hp := (physHermite (n + 1) : ℝ → ℝ) y
  set c := 1 / √(2 ^ n * (n ! : ℝ))
  set cp := 1 / √(2 ^ (n + 1) * ((n + 1) ! : ℝ))
  set cm := 1 / √(2 ^ (n - 1) * ((n - 1) ! : ℝ))
  have hR : x * (c * K * Hn * E) =
      Q.ξ * √(((n : ℝ) + 1) / 2) * (cp * K * Hp * E) +
        Q.ξ * √((n : ℝ) / 2) * (cm * K * Hm * E) := by
    rw [hRec]
    linear_combination (c * K * Hn * E) * hx +
      Q.ξ * K * E * ((n * Hm - y * Hn) * hUp - Hm * hDown)
  exact_mod_cast hR

/-- Orthonormality as Lebesgue integrals of real eigenfunction products. -/
private lemma integral_eigenfunction_mul (Q : HarmonicOscillator) (m p : ℕ) :
    ∫ x : ℝ, Q.eigenfunction m x * Q.eigenfunction p x = if m = p then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp Q.eigenfunction_orthonormal) m p
  rw [HilbertSpace.inner_mk_mk] at h
  simpa using h

private lemma integrable_eigenfunction_mul (Q : HarmonicOscillator) (m p : ℕ) :
    Integrable (fun x : ℝ => Q.eigenfunction m x * Q.eigenfunction p x) :=
  MemLp.integrable_mul (p := 2) (q := 2) (Q.eigenfunction_memHS m) (Q.eigenfunction_memHS p)

/-- The position integrand as a combination of eigenfunction products. -/
private lemma position_integrand (Q : HarmonicOscillator) (m n : ℕ) :
    (fun x : ℝ => Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x)) =
      fun x => ((Q.ξ * √(((n : ℝ) + 1) / 2) : ℝ) : ℂ) *
          (Q.eigenfunction m x * Q.eigenfunction (n + 1) x) +
        ((Q.ξ * √((n : ℝ) / 2) : ℝ) : ℂ) *
          (Q.eigenfunction m x * Q.eigenfunction (n - 1) x) := by
  funext x
  rw [x_mul_eigenfunction]
  ring

private lemma integrable_position_integrand (Q : HarmonicOscillator) (m n : ℕ) :
    Integrable (fun x : ℝ => Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x)) := by
  rw [position_integrand]
  exact ((integrable_eigenfunction_mul Q m _).const_mul _).add
    ((integrable_eigenfunction_mul Q m _).const_mul _)

/-- **Explicit coordinate matrix elements.**
`⟨m|x|n⟩ = ξ (√((n + 1) / 2) δ_{m, n+1} + √(n / 2) δ_{m+1, n})`, `ξ = √(ℏ / (m ω))`. -/
theorem positionMatrixElement_eq (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
    (m n : ℕ) :
    positionMatrixElement Q m n =
      ((Q.ξ * ((if m = n + 1 then √(((n : ℝ) + 1) / 2) else 0) +
        (if m + 1 = n then √((n : ℝ) / 2) else 0)) : ℝ) : ℂ) := by
  unfold positionMatrixElement
  simp only [HarmonicOscillator.eigenfunction_conj]
  rw [position_integrand, integral_add ((integrable_eigenfunction_mul Q m _).const_mul _)
      ((integrable_eigenfunction_mul Q m _).const_mul _),
    integral_const_mul, integral_const_mul, integral_eigenfunction_mul,
    integral_eigenfunction_mul]
  split_ifs <;> first
    | omega
    | (push_cast; ring1)
    | (obtain rfl : n = 0 := by omega
       simp)

/-- **Selection rule Δv = ±1.** The coordinate couples only adjacent levels. -/
theorem positionMatrixElement_ne_zero_iff
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (m n : ℕ) :
    positionMatrixElement Q m n ≠ 0 ↔ m = n + 1 ∨ n = m + 1 := by
  rw [positionMatrixElement_eq, ne_eq, Complex.ofReal_eq_zero, _root_.mul_eq_zero, not_or]
  have hξ : Q.ξ ≠ 0 := Q.ξ_ne_zero
  rcases (by omega : m = n + 1 ∨ n = m + 1 ∨ (m ≠ n + 1 ∧ m + 1 ≠ n)) with h | h | ⟨h1, h2⟩
  · subst h
    have hNe : ¬ (n + 1 + 1 = n) := by omega
    have hS : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp [hξ, hNe, hS]
  · subst h
    have hNe : ¬ (m = m + 1 + 1) := by omega
    have hS : √((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp [hξ, hNe, hS]
  · have h3 : n ≠ m + 1 := by omega
    simp [h1, h2, h3]

/-- **Harmonic infrared selection rule.** For a dipole linear in the coordinate with nonzero
slope, a transition between distinct levels is allowed exactly when `Δv = ±1`. -/
theorem dipoleMatrixElement_ne_zero_iff
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (μ₀ μ₁ : ℝ) (m n : ℕ)
    (hSlope : μ₁ ≠ 0) (hTransition : m ≠ n) :
    dipoleMatrixElement Q μ₀ μ₁ m n ≠ 0 ↔ m = n + 1 ∨ n = m + 1 := by
  have hEq : dipoleMatrixElement Q μ₀ μ₁ m n = (μ₁ : ℂ) * positionMatrixElement Q m n := by
    unfold dipoleMatrixElement positionMatrixElement
    simp only [HarmonicOscillator.eigenfunction_conj]
    have hFun : (fun x : ℝ => Q.eigenfunction m x *
        (((μ₀ + μ₁ * x : ℝ) : ℂ) * Q.eigenfunction n x)) =
        fun x => (μ₀ : ℂ) * (Q.eigenfunction m x * Q.eigenfunction n x) +
          (μ₁ : ℂ) * (Q.eigenfunction m x * ((x : ℂ) * Q.eigenfunction n x)) := by
      funext x
      push_cast
      ring
    rw [hFun, integral_add ((integrable_eigenfunction_mul Q m n).const_mul _)
        ((integrable_position_integrand Q m n).const_mul _),
      integral_const_mul, integral_const_mul, integral_eigenfunction_mul, ite_eq_right_iff.mpr (fun h => absurd h hTransition),
      mul_zero, zero_add]
  rw [hEq, ne_eq, _root_.mul_eq_zero, not_or, ← positionMatrixElement_ne_zero_iff Q m n]
  simp [hSlope]

end Coelestis.VibrationRotation
