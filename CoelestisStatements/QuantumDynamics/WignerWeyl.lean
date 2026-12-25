import CoelestisStatements.QuantumDynamics.WeylMoyalPolynomial
import CoelestisStatements.QuantumDynamics.WignerSchwartz

/-!
# Weyl correspondence and Moyal evolution for Wigner functions of Schwartz states (QD-13)

Theory. The Wigner function `W` of a state `ψ` is the phase-space representative of `|ψ⟩⟨ψ|`
under Weyl quantization: averaging a symbol `f(x, p)` against `W` gives the expectation value of
the Weyl-ordered operator `Ŵ(f)`, and when `ψ` solves the Schrödinger equation `W` evolves by the
Moyal bracket, `∂ₜW = {H, W}_M`. Here that bracket is written out as its odd-derivative series in
`∂ₚ`; `W` is not a polynomial, so the polynomial `moyalBracket` of `WeylMoyalPolynomial` does not
apply to it, and no theorem identifies the two.

Version (one degree of freedom, Schwartz states, polynomial symbols and potentials).
* States are Schwartz functions `ψ ∈ 𝓢(ℝ, ℂ)`; `ħ > 0` where stated; `wigner` is the Wigner
  function of `WignerSchwartz`.
* Operators on `𝓢(ℝ, ℂ)`: `posOpS` (multiplication by `x`) and `momOpS ħ = -iħ d/dx`, with
  `[x̂, p̂] = iħ` proved (`posOpS_momOpS_commutator`).
* `ccrWeylQuant X P` is McCoy's symmetric ordering `2^{-a} ∑ₖ C(a,k) Xᵏ Pᵇ X^(a-k)` of `xᵃpᵇ`,
  extended linearly, for any pair of elements of a complex algebra. The polynomial-space map
  `weylQuant` of `WeylMoyalPolynomial` is this map for `x̂ = X·` and `p̂ = -iħ d/dx` on `ℂ[x]`
  (`weylQuant_eq_ccrWeylQuant`, by definition).
* Polynomial symbols are evaluated as `MvPolynomial.eval ![x, p]`.
* Dynamics: a path `t ↦ ψ t` in `𝓢(ℝ, ℂ)` whose difference quotients converge in the Schwartz
  topology to `ψ' t` (a hypothesis), with `iħ ψ' t = Ĥ ψ t` for `Ĥ = p̂²/2m + V(x̂)`, `V` a real
  polynomial and `m ≠ 0` (a hypothesis); `Ĥ` is `schrodingerHam`.

Results.
* `ccrWeylMono_eq_swap`: if `XP - PX = c`, the x-symmetric and p-symmetric McCoy forms agree,
  `2^{-a} ∑ₖ C(a,k) Xᵏ Pᵇ X^(a-k) = 2^{-b} ∑ⱼ C(b,j) Pʲ Xᵃ P^(b-j)`.
* `integral_momentum_pow_mul_wigner_at`: `∫ pᵇ W(x,p) dp = 2^{-b} ∑ⱼ C(b,j) conj(p̂ʲψ)(x) (p̂^(b-j)ψ)(x)`.
* `integral_symbol_mul_wigner`: for every polynomial symbol `f`,
  `∫ (∫ f(x,p) W(x,p) dp) dx = ⟨ψ, Ŵ(f) ψ⟩`.
* `integral_polynomial_momentum_mul_wigner`: `∫ K(p) (∫ W dx) dp = ⟨ψ, K(p̂) ψ⟩` for every
  polynomial `K`.
* `hasDerivAt_wigner_position`, `iteratedDeriv_wigner_momentum`: `∂ₓW` and `∂ₚᵏW` exist and are
  given by the correlation integrals.
* `moyal_evolution_wigner`: `∂ₜW = -(p/m) ∂ₓW + ∑ⱼ V⁽²ʲ⁺¹⁾(x)/(2j+1)! (-ħ²/4)ʲ ∂ₚ^(2j+1) W`,
  which is the odd-derivative series form of the Moyal bracket `{H, W}_M`, with the odd-order terms `(ħ/2i)^(k-1)/k! V⁽ᵏ⁾ ∂ₚᵏW`;
  `V⁽ᵏ⁾/k!` is written `hasseDeriv k V`. The right-hand side is this explicit series, not
  `moyalBracket` applied to `W`.

Proof sketch. The swap identity follows from the two McCoy recursions, which hold for any
pair with `[X, P] = c`, applied to `(X, P, c)` and `(P, X, -c)`. For the moment formula,
`pᵇ W` is the inverse Fourier transform of `(iħ ∂_y)ᵇ` of the correlation `conj ψ(x+y/2) ψ(x-y/2)`;
Fourier inversion evaluates it at `y = 0`, and the Leibniz rule gives the binomial sum. Symmetry of
`p̂` (Plancherel) and of `x̂` then match it with `⟨ψ, Ŵ(xᵃpᵇ) ψ⟩` in the p-symmetric form, and
linearity (with the integrability of each term) covers all symbols. For the evolution, `W` is an
`L²` inner product of two continuous linear images of `ψ`, so its time derivative follows from the
product rule; `∂ₓW` is obtained by dominated differentiation under the integral, `∂ₚᵏW` from
`∂(𝓕⁻g) = 𝓕⁻(2πi y g)`. The Schrödinger equation and the exact Taylor expansion
`V(x+y/2) - V(x-y/2) = 2 ∑ₖ odd V⁽ᵏ⁾(x)/k! (y/2)ᵏ` turn the derivative into the odd-derivative Moyal series.

Not covered here: mixed states (`WignerMixed`), joint integrability of `f W` on `ℝ²` (the
averages here are iterated integrals; `WignerJoint` proves joint integrability and Fubini),
non-polynomial symbols and potentials, existence of solutions of the Schrödinger equation for
general initial data (the path and its Schwartz-topology derivative are hypotheses; `WignerGaussian`
constructs stationary solutions), and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MvPolynomial Finset

section CCR

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Unnormalised McCoy sum `∑ₖ C(a,k) Xᵏ Pᵇ X^(a-k)` in any complex algebra. -/
noncomputable def ccrWeylSum (X P : A) (a b : ℕ) : A :=
  ∑ k ∈ range (a + 1), (a.choose k : ℂ) • (X ^ k * P ^ b * X ^ (a - k))

/-- McCoy's symmetric ordering `2^{-a} ∑ₖ C(a,k) Xᵏ Pᵇ X^(a-k)` of `x^a p^b` for a pair `X, P`. -/
noncomputable def ccrWeylMono (X P : A) (a b : ℕ) : A :=
  ((2 : ℂ) ^ a)⁻¹ • ccrWeylSum X P a b

/-- Weyl quantization of polynomial symbols with respect to a pair `X, P` of algebra elements. -/
noncomputable def ccrWeylQuant (X P : A) : PhaseSym →ₗ[ℂ] A :=
  (basisMonomials (Fin 2) ℂ).constr ℂ fun s => ccrWeylMono X P (s 0) (s 1)

variable (X P : A) (c : ℂ) (hCCR : X * P - P * X = c • 1)
include hCCR

/-- **McCoy's two symmetric forms agree.** For any pair with `XP - PX = c`,
`2^{-a} ∑ₖ C(a,k) Xᵏ Pᵇ X^(a-k) = 2^{-b} ∑ⱼ C(b,j) Pʲ Xᵃ P^(b-j)`. -/
theorem ccrWeylMono_eq_swap (a b : ℕ) : ccrWeylMono X P a b = ccrWeylMono P X b a := by
  sorry

end CCR

/-- The polynomial-space Weyl map is the CCR-generic one for `x̂ = X·`, `p̂ = -iħ d/dx`. -/
theorem weylQuant_eq_ccrWeylQuant (ħ : ℝ) : weylQuant ħ = ccrWeylQuant posOp (momOp ħ) := by
  sorry

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate LineDeriv

/-- Position operator `x̂ψ = xψ` on `𝓢(ℝ, ℂ)`. -/
noncomputable def posOpS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))

theorem posOpS_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : posOpS ψ x = (x : ℂ) * ψ x := by
  sorry

/-- **Canonical commutation relation on Schwartz space:** `[x̂, p̂] = iħ`. -/
theorem posOpS_momOpS_commutator (ħ : ℝ) :
    posOpS * momOpS ħ - momOpS ħ * posOpS =
      (Complex.I * ħ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) := by
  sorry

/-- **Momentum moments of the Wigner function at fixed `x`.**
`∫ pᵇ W(x,p) dp = 2^{-b} ∑ⱼ C(b,j) conj((p̂ʲψ)(x)) (p̂^(b-j)ψ)(x)`. -/
theorem integral_momentum_pow_mul_wigner_at (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * wigner ħ ψ x p =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1),
        (b.choose j : ℂ) * (conj ((momOpS ħ ^ j) ψ x) * (momOpS ħ ^ (b - j)) ψ x) := by
  sorry

/-- **Weyl correspondence for Wigner functions.** For every polynomial symbol `f(x, p)`, the
phase-space average of `f` against the Wigner function of a Schwartz state is the expectation value
of the Weyl-ordered operator `Ŵ(f)` built from `x̂` and `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)`. -/
theorem integral_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p =
      ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x := by
  sorry

/-- **Momentum polynomials.** For every polynomial `K`, `∫ K(p) (∫ W dx) dp = ⟨ψ, K(p̂) ψ⟩`. -/
theorem integral_polynomial_momentum_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ))
    (K : Polynomial ℂ) :
    ∫ p : ℝ, K.eval (p : ℂ) * ∫ x, wigner ħ ψ x p =
      ∫ x, conj (ψ x) * Polynomial.aeval (momOpS ħ) K ψ x := by
  sorry

section Evolution

open Filter Topology Polynomial

/-! Position derivative by differentiation under the integral sign. -/

/-- **Position derivative of the Wigner function** (differentiation under the integral sign):
`∂ₓW(x,p) = (2πħ)⁻¹ ∫ (conj ψ'(x+y/2) ψ(x-y/2) + conj ψ(x+y/2) ψ'(x-y/2)) e^{ipy/ħ} dy`. -/
theorem hasDerivAt_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    HasDerivAt (fun x' => wigner ħ ψ x' p)
      (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, (conj (deriv (ψ : ℝ → ℂ) (x + y / 2)) * ψ (x - y / 2) +
            conj (ψ (x + y / 2)) * deriv (ψ : ℝ → ℂ) (x - y / 2)) *
          Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)) x := by
  sorry

/-! Momentum derivatives of the Wigner function. -/

/-- **Momentum derivatives of the Wigner function:**
`∂ₚᵏ W(x,p) = (2πħ)⁻¹ 𝓕⁻[(iy/ħ)ᵏ C_x](p / 2πħ)`, with `C_x` the correlation. -/
theorem iteratedDeriv_wigner_momentum (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) (k : ℕ)
    (p : ℝ) :
    iteratedDeriv k (fun p' => wigner ħ ψ x p') p =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ ((((Complex.I / ħ) • posOpS) ^ k) (wignerCorrS ψ x)) (p / (2 * Real.pi * ħ)) := by
  sorry

/-! The Schrödinger generator and the Moyal identity. -/

/-- The Schrödinger operator `Ĥ = p̂²/2m + V(x̂)` on `𝓢(ℝ, ℂ)` for a real polynomial potential. -/
noncomputable def schrodingerHam (ħ m : ℝ) (V : Polynomial ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((2 * m : ℝ) : ℂ)⁻¹ • momOpS ħ ^ 2 + Polynomial.aeval posOpS (V.map (algebraMap ℝ ℂ))

/-- **Moyal evolution of the Wigner function.** Let `t ↦ ψ t` be a path in `𝓢(ℝ, ℂ)` that is
differentiable at `t` in the Schwartz topology with derivative `ψ' t` and solves the Schrödinger
equation `iħ ψ' t = Ĥ ψ t` there, `Ĥ = p̂²/2m + V(x̂)` with `V` a real polynomial. Then
`∂ₜW = -(p/m) ∂ₓW + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW`, written with `k = 2j + 1`,
`V⁽ᵏ⁾/k! = hasseDeriv k V` and `(ħ/2i)^(2j) = (-ħ²/4)^j`. This is `∂ₜW = {H, W}_M` with the Moyal
bracket written as its odd-derivative series; the polynomial `moyalBracket` of
`WeylMoyalPolynomial` is not applied to `W`, which is not a polynomial. -/
theorem moyal_evolution_wigner (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (ψ ψ' : ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 (ψ' t)))
    (hSchr : (Complex.I * ħ) • ψ' t = schrodingerHam ħ m V (ψ t)) (x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ∑ j ∈ range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner ħ (ψ t) x p') p) t := by
  sorry

end Evolution

end Coelestis.QuantumDynamics
