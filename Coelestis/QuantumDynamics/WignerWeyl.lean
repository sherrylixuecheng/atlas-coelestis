import Coelestis.QuantumDynamics.WeylMoyalPolynomial
import Coelestis.QuantumDynamics.WignerSchwartz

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

private lemma ccr_sum_range_choose_succ {M : Type*} [AddCommGroup M] [Module ℂ M] (u : ℕ → M)
    (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℂ) • u k =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) • u k +
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) • u (k + 1) := by
  simp only [Nat.cast_smul_eq_nsmul]
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, add_smul, sum_add_distrib, Nat.choose_zero_right, one_smul]
  rw [sum_range_succ' (fun k => n.choose k • u k) n,
    sum_range_succ (fun k => n.choose (k + 1) • u (k + 1)) n]
  simp only [Nat.choose_succ_self, zero_smul, add_zero, Nat.choose_zero_right, one_smul]
  abel

omit [Algebra ℂ A] in
private lemma ccr_ring_sandwich (x y P z : A) (hy : Commute x y) (hz : Commute x z) :
    x * (y * P * z) - y * P * z * x = y * (x * P - P * x) * z := by
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc x y, hy.eq, ← hz.eq]
  simp only [mul_assoc]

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

private lemma ccr_P_X : P * X = X * P - c • 1 := by rw [← hCCR]; abel

private lemma ccr_X_P_pow (b : ℕ) :
    X * P ^ (b + 1) - P ^ (b + 1) * X = (((b : ℂ) + 1) * c) • P ^ b := by
  induction b with
  | zero => simp [hCCR]
  | succ b ih =>
    have hSplit : X * P ^ (b + 1 + 1) - P ^ (b + 1 + 1) * X =
        (X * P ^ (b + 1) - P ^ (b + 1) * X) * P + P ^ (b + 1) * (X * P - P * X) := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]; abel
    rw [hSplit, ih, hCCR, smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ]
    push_cast
    module

private lemma ccr_P_X_pow (k : ℕ) :
    P * X ^ (k + 1) = X ^ (k + 1) * P - (((k : ℂ) + 1) * c) • X ^ k := by
  induction k with
  | zero => simpa using ccr_P_X X P c hCCR
  | succ k ih =>
    have hSplit : P * X ^ (k + 1 + 1) = P * X ^ (k + 1) * X := by
      rw [mul_assoc, ← pow_succ]
    have hShift : X ^ (k + 1) * (P * X) = X ^ (k + 1 + 1) * P - c • X ^ (k + 1) := by
      rw [ccr_P_X X P c hCCR, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ← pow_succ]
    rw [hSplit, ih, sub_mul, smul_mul_assoc, mul_assoc, hShift, ← pow_succ]
    push_cast
    module

omit hCCR in
private lemma ccrWeylSum_succ_left (a b : ℕ) :
    ccrWeylSum X P (a + 1) b = ccrWeylSum X P a b * X + X * ccrWeylSum X P a b := by
  unfold ccrWeylSum
  rw [ccr_sum_range_choose_succ (fun k => X ^ k * P ^ b * X ^ (a + 1 - k)) a, sum_mul, mul_sum]
  have hA : ∀ k ∈ range (a + 1),
      (a.choose k : ℂ) • (X ^ k * P ^ b * X ^ (a + 1 - k)) =
      (a.choose k : ℂ) • (X ^ k * P ^ b * X ^ (a - k)) * X := by
    intro k hk
    have hk' : k ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show a + 1 - k = a - k + 1 by omega, pow_succ]
    simp only [smul_mul_assoc, mul_assoc]
  have hB : ∀ k ∈ range (a + 1),
      (a.choose k : ℂ) • (X ^ (k + 1) * P ^ b * X ^ (a + 1 - (k + 1))) =
      X * (a.choose k : ℂ) • (X ^ k * P ^ b * X ^ (a - k)) := by
    intro k _
    rw [show a + 1 - (k + 1) = a - k by omega, pow_succ']
    simp only [mul_smul_comm, mul_assoc]
  rw [sum_congr rfl hA, sum_congr rfl hB]

private lemma ccr_X_commutator_weylSum (a b : ℕ) :
    X * ccrWeylSum X P a (b + 1) - ccrWeylSum X P a (b + 1) * X =
      (((b : ℂ) + 1) * c) • ccrWeylSum X P a b := by
  unfold ccrWeylSum
  rw [mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hS := ccr_ring_sandwich X (X ^ k) (P ^ (b + 1)) (X ^ (a - k))
    (Commute.self_pow X k) (Commute.self_pow X (a - k))
  rw [ccr_X_P_pow X P c hCCR, mul_smul_comm, smul_mul_assoc] at hS
  rw [mul_smul_comm, smul_mul_assoc, smul_comm _ ((a.choose k : ℕ) : ℂ), ← hS]
  module

omit hCCR in
private lemma ccrWeylMono_zero_right (a : ℕ) : ccrWeylMono X P a 0 = X ^ a := by
  unfold ccrWeylMono ccrWeylSum
  have hTerm : ∀ k ∈ range (a + 1), (a.choose k : ℂ) • (X ^ k * P ^ 0 * X ^ (a - k)) =
      (a.choose k : ℂ) • X ^ a := by
    intro k hk
    have hk' : k ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [pow_zero, mul_one, ← pow_add, Nat.add_sub_cancel' hk']
  have hSum : ∑ k ∈ range (a + 1), (a.choose k : ℂ) = 2 ^ a := by
    exact_mod_cast Nat.sum_range_choose a
  rw [sum_congr rfl hTerm, ← sum_smul, hSum, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

omit hCCR in
private lemma ccrWeylMono_zero_left (b : ℕ) : ccrWeylMono X P 0 b = P ^ b := by
  simp [ccrWeylMono, ccrWeylSum]

private lemma ccrWeylMono_succ_left (a b : ℕ) :
    ccrWeylMono X P (a + 1) (b + 1) =
      X * ccrWeylMono X P a (b + 1) - (c / 2 * ((b : ℂ) + 1)) • ccrWeylMono X P a b := by
  unfold ccrWeylMono
  rw [ccrWeylSum_succ_left]
  have hc := ccr_X_commutator_weylSum X P c hCCR a b
  have hSx : ccrWeylSum X P a (b + 1) * X =
      X * ccrWeylSum X P a (b + 1) - (((b : ℂ) + 1) * c) • ccrWeylSum X P a b := by
    rw [← hc]; abel
  rw [hSx, mul_smul_comm, pow_succ]
  module

private lemma ccr_P_mul_weylSum (a b : ℕ) :
    P * ccrWeylSum X P (a + 1) b =
      ccrWeylSum X P (a + 1) (b + 1) - (((a : ℂ) + 1) * c) • ccrWeylSum X P a b := by
  unfold ccrWeylSum
  rw [mul_sum, sum_range_succ' (fun k => P * (((a + 1).choose k : ℂ) •
      (X ^ k * P ^ b * X ^ (a + 1 - k)))),
    sum_range_succ' (fun k => (((a + 1).choose k : ℂ) •
      (X ^ k * P ^ (b + 1) * X ^ (a + 1 - k))))]
  have hTerm : ∀ j ∈ range (a + 1),
      P * (((a + 1).choose (j + 1) : ℂ) •
        (X ^ (j + 1) * P ^ b * X ^ (a + 1 - (j + 1)))) =
        ((a + 1).choose (j + 1) : ℂ) •
          (X ^ (j + 1) * P ^ (b + 1) * X ^ (a + 1 - (j + 1))) -
          (((a : ℂ) + 1) * c) • ((a.choose j : ℂ) • (X ^ j * P ^ b * X ^ (a - j))) := by
    intro j _
    have hChoose : ((a + 1).choose (j + 1) : ℂ) * (((j : ℂ) + 1) * c) =
        ((a : ℂ) + 1) * c * (a.choose j : ℂ) := by
      have hC : ((a : ℂ) + 1) * (a.choose j : ℂ) = ((a + 1).choose (j + 1) : ℂ) * ((j : ℂ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq a j
      linear_combination -c * hC
    rw [show a + 1 - (j + 1) = a - j by omega, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      ccr_P_X_pow X P c hCCR, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (X ^ (j + 1)) P, ← pow_succ']
    simp only [smul_sub, smul_smul, hChoose]
  have hZero : P * (((a + 1).choose 0 : ℂ) • (X ^ 0 * P ^ b * X ^ (a + 1 - 0))) =
      ((a + 1).choose 0 : ℂ) • (X ^ 0 * P ^ (b + 1) * X ^ (a + 1 - 0)) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, one_mul, Nat.sub_zero]
    rw [← mul_assoc, ← pow_succ']
  rw [sum_congr rfl hTerm, sum_sub_distrib, ← smul_sum, hZero]
  abel

private lemma ccrWeylMono_succ_right (a b : ℕ) :
    ccrWeylMono X P (a + 1) (b + 1) =
      P * ccrWeylMono X P (a + 1) b + (c / 2 * ((a : ℂ) + 1)) • ccrWeylMono X P a b := by
  unfold ccrWeylMono
  rw [mul_smul_comm, ccr_P_mul_weylSum X P c hCCR, pow_succ]
  module

/-- **McCoy's two symmetric forms agree.** For any pair with `XP - PX = c`,
`2^{-a} ∑ₖ C(a,k) Xᵏ Pᵇ X^(a-k) = 2^{-b} ∑ⱼ C(b,j) Pʲ Xᵃ P^(b-j)`. -/
theorem ccrWeylMono_eq_swap (a b : ℕ) : ccrWeylMono X P a b = ccrWeylMono P X b a := by
  have hSwap : P * X - X * P = (-c) • 1 := by rw [neg_smul, ← hCCR]; abel
  induction a generalizing b with
  | zero => rw [ccrWeylMono_zero_left, ccrWeylMono_zero_right]
  | succ a ih =>
    rcases b with _ | b
    · rw [ccrWeylMono_zero_right, ccrWeylMono_zero_left]
    · rw [ccrWeylMono_succ_left X P c hCCR, ih, ih,
        ccrWeylMono_succ_right P X (-c) hSwap b a]
      module

end CCR

/-- The polynomial-space Weyl map is the CCR-generic one for `x̂ = X·`, `p̂ = -iħ d/dx`. -/
theorem weylQuant_eq_ccrWeylQuant (ħ : ℝ) : weylQuant ħ = ccrWeylQuant posOp (momOp ħ) := rfl

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate LineDeriv

private lemma clm_pow_succ_apply (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (T ^ (j + 1)) φ = T ((T ^ j) φ) := by
  rw [pow_succ']; rfl

private lemma clm_pow_succ_apply' (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (T ^ (j + 1)) φ = (T ^ j) (T φ) := by
  rw [pow_succ]; rfl

private lemma ofReal_temperate : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop

/-- Position operator `x̂ψ = xψ` on `𝓢(ℝ, ℂ)`. -/
noncomputable def posOpS : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))

theorem posOpS_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : posOpS ψ x = (x : ℂ) * ψ x := by
  rw [posOpS, smulLeftCLM_apply_apply ofReal_temperate, smul_eq_mul]

private lemma posOpS_pow_apply (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (posOpS ^ k) ψ x = (x : ℂ) ^ k * ψ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [clm_pow_succ_apply, posOpS_apply, ih, pow_succ]; ring

/-- **Canonical commutation relation on Schwartz space:** `[x̂, p̂] = iħ`. -/
theorem posOpS_momOpS_commutator (ħ : ℝ) :
    posOpS * momOpS ħ - momOpS ħ * posOpS =
      (Complex.I * ħ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) := by
  refine ContinuousLinearMap.ext fun ψ => SchwartzMap.ext fun x => ?_
  have hFun : (posOpS ψ : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * ψ y := funext (posOpS_apply ψ)
  have hD : deriv (posOpS ψ : ℝ → ℂ) x = ψ x + (x : ℂ) * deriv (ψ : ℝ → ℂ) x := by
    rw [hFun]
    have h : HasDerivAt (fun y : ℝ => (y : ℂ) * ψ y)
        (((1 : ℝ) : ℂ) * ψ x + (x : ℂ) * deriv (ψ : ℝ → ℂ) x) x :=
      ((hasDerivAt_id x).ofReal_comp).mul (ψ.differentiableAt (x := x)).hasDerivAt
    rw [h.deriv]
    push_cast
    ring
  change posOpS (momOpS ħ ψ) x - momOpS ħ (posOpS ψ) x = (Complex.I * ħ) • ψ x
  rw [posOpS_apply, momOpS_apply, momOpS_apply, hD, smul_eq_mul]
  ring

/-- The Schrödinger operator `Ĥ = p̂²/2m + V(x̂)` on `𝓢(ℝ, ℂ)` for a real polynomial potential. -/
noncomputable def schrodingerHam (ħ m : ℝ) (V : Polynomial ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((2 * m : ℝ) : ℂ)⁻¹ • momOpS ħ ^ 2 + Polynomial.aeval posOpS (V.map (algebraMap ℝ ℂ))

private lemma affine_upper' (a b : ℝ) (hb : b ≠ 0) :
    ∃ (k : ℕ) (C : ℝ), ∀ y : ℝ, ‖y‖ ≤ C * (1 + ‖a + b * y‖) ^ k := by
  refine ⟨1, (1 + |a|) / |b|, fun y => ?_⟩
  have hb' : 0 < |b| := abs_pos.mpr hb
  simp only [Real.norm_eq_abs, pow_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  have hTri : |b * y| ≤ |a + b * y| + |a| := by
    have := abs_sub (a + b * y) a
    simpa using this
  rw [abs_mul] at hTri
  nlinarith [abs_nonneg a, abs_nonneg (a + b * y), abs_nonneg y, abs_nonneg b]

private noncomputable def affS' (a b : ℝ) (hb : b ≠ 0) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  compCLM ℂ (g := fun y : ℝ => a + b * y) (by fun_prop) (affine_upper' a b hb) ψ

private lemma affS'_apply (a b : ℝ) (hb : b ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    affS' a b hb ψ y = ψ (a + b * y) := rfl

private noncomputable def conjS' (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ

private lemma conjS'_apply (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) : conjS' ψ y = conj (ψ y) := rfl

private noncomputable def mulS (u v : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  pairing (ContinuousLinearMap.mul ℂ ℂ) u v

private lemma mulS_apply (u v : 𝓢(ℝ, ℂ)) (y : ℝ) : mulS u v y = u y * v y := by
  simp [mulS, pairing_apply_apply]

private lemma integrable_conj_mul (φ χ : 𝓢(ℝ, ℂ)) : Integrable (fun x => conj (φ x) * χ x) := by
  have hEq : (fun x => conj (φ x) * χ x) = ⇑(mulS (conjS' φ) χ) :=
    funext fun x => by rw [mulS_apply, conjS'_apply]
  rw [hEq]
  exact (mulS (conjS' φ) χ).integrable

private lemma hasDerivAt_affine (a b y : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun y => ψ (a + b * y)) ((b : ℂ) * deriv (ψ : ℝ → ℂ) (a + b * y)) y := by
  have hInner : HasDerivAt (fun y : ℝ => a + b * y) b y := by
    simpa using ((hasDerivAt_id y).const_mul b).const_add a
  have h := (ψ.differentiableAt (x := a + b * y)).hasDerivAt.scomp y hInner
  rw [Complex.real_smul] at h
  exact h

private lemma momOpS_neg_affS (ħ a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    momOpS (-ħ) (affS' a b hb φ) = ((-b : ℝ) : ℂ) • affS' a b hb (momOpS ħ φ) := by
  ext y
  have hFun : (affS' a b hb φ : ℝ → ℂ) = fun y => φ (a + b * y) := funext (affS'_apply a b hb φ)
  rw [momOpS_apply, smul_apply, affS'_apply, momOpS_apply, hFun,
    (hasDerivAt_affine a b y φ).deriv, smul_eq_mul]
  push_cast
  ring

private lemma momOpS_neg_conj_affS (ħ a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    momOpS (-ħ) (conjS' (affS' a b hb φ)) = (b : ℂ) • conjS' (affS' a b hb (momOpS ħ φ)) := by
  ext y
  have hFun : (conjS' (affS' a b hb φ) : ℝ → ℂ) = fun y => star (φ (a + b * y)) := rfl
  have hD := (hasDerivAt_affine a b y φ).star
  rw [momOpS_apply, smul_apply, conjS'_apply, affS'_apply, momOpS_apply, hFun,
    hD.deriv, smul_eq_mul]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma momOpS_neg_pow_affS (ħ a b : ℝ) (hb : b ≠ 0) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (momOpS (-ħ) ^ j) (affS' a b hb φ) =
      (((-b : ℝ) : ℂ) ^ j) • affS' a b hb ((momOpS ħ ^ j) φ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [clm_pow_succ_apply, ih, map_smul, momOpS_neg_affS, smul_smul, ← clm_pow_succ_apply,
      ← pow_succ]

private lemma momOpS_neg_pow_conj_affS (ħ a b : ℝ) (hb : b ≠ 0) (j : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (momOpS (-ħ) ^ j) (conjS' (affS' a b hb φ)) =
      ((b : ℂ) ^ j) • conjS' (affS' a b hb ((momOpS ħ ^ j) φ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [clm_pow_succ_apply, ih, map_smul, momOpS_neg_conj_affS, smul_smul, ← clm_pow_succ_apply,
      ← pow_succ]

private lemma momOpS_mulS (ħ : ℝ) (u v : 𝓢(ℝ, ℂ)) :
    momOpS ħ (mulS u v) = mulS (momOpS ħ u) v + mulS u (momOpS ħ v) := by
  ext y
  have hFun : (mulS u v : ℝ → ℂ) = fun y => u y * v y := funext (mulS_apply u v)
  have h : HasDerivAt (fun y => u y * v y)
      (deriv (u : ℝ → ℂ) y * v y + u y * deriv (v : ℝ → ℂ) y) y :=
    (u.differentiableAt (x := y)).hasDerivAt.mul (v.differentiableAt (x := y)).hasDerivAt
  rw [add_apply, mulS_apply, mulS_apply, momOpS_apply, momOpS_apply, momOpS_apply, hFun, h.deriv]
  ring

private lemma momOpS_pow_mulS (ħ : ℝ) (b : ℕ) (u v : 𝓢(ℝ, ℂ)) :
    (momOpS ħ ^ b) (mulS u v) =
      ∑ j ∈ range (b + 1), (b.choose j : ℂ) • mulS ((momOpS ħ ^ j) u) ((momOpS ħ ^ (b - j)) v) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [clm_pow_succ_apply, ih, map_sum]
    simp_rw [map_smul, momOpS_mulS, smul_add]
    rw [sum_add_distrib, ccr_sum_range_choose_succ (fun j => mulS ((momOpS ħ ^ j) u)
      ((momOpS ħ ^ (b + 1 - j)) v)) b, add_comm]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← clm_pow_succ_apply, show b + 1 - j = b - j + 1 by omega]
    · refine sum_congr rfl fun j _ => ?_
      rw [← clm_pow_succ_apply, show b + 1 - (j + 1) = b - j by omega]

private lemma fourierInv_momOpS_neg (ħ : ℝ) (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕⁻ (momOpS (-ħ) g) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) * 𝓕⁻ g ξ := by
  have hD : derivCLM ℂ ℂ g = ∂_{(1 : ℝ)} g := by
    ext x
    rw [derivCLM_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hS : momOpS (-ħ) g = (-(Complex.I * ((-ħ : ℝ) : ℂ))) • ∂_{(1 : ℝ)} g := by
    rw [← hD]; rfl
  rw [hS, fourierInv_smul, fourierInv_lineDerivOp_eq]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring_nf
  rw [smulLeftCLM_apply_apply (by fun_prop)]
  rw [Complex.real_smul]
  ring

private lemma fourierInv_momOpS_neg_pow (ħ : ℝ) (g : 𝓢(ℝ, ℂ)) (b : ℕ) (ξ : ℝ) :
    𝓕⁻ ((momOpS (-ħ) ^ b) g) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * 𝓕⁻ g ξ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [clm_pow_succ_apply, fourierInv_momOpS_neg, ih, pow_succ']
    ring

private lemma integral_fourierInv (h : 𝓢(ℝ, ℂ)) : ∫ ξ, 𝓕⁻ h ξ = h 0 := by
  have hh := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0)
    (FourierInvPair.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)) h)
  rw [← hh, fourier_coe, Real.fourier_eq]
  simp

private lemma integral_pow_mul_fourierInv (ħ : ℝ) (hħ : 0 < ħ) (g : 𝓢(ℝ, ℂ)) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ g (p / (2 * Real.pi * ħ))) =
      (momOpS (-ħ) ^ b) g 0 := by
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  have hPt : ∀ p : ℝ, (p : ℂ) ^ b * (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ g (p / (2 * Real.pi * ħ))) =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ ((momOpS (-ħ) ^ b) g) (p / (2 * Real.pi * ħ)) := by
    intro p
    rw [fourierInv_momOpS_neg_pow, mul_div_cancel₀ _ hc.ne']
    ring
  simp_rw [hPt]
  rw [integral_const_mul, Measure.integral_comp_div (fun ξ => 𝓕⁻ ((momOpS (-ħ) ^ b) g) ξ),
    abs_of_pos hc, integral_fourierInv, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_mul]

private lemma wignerCorrS_eq_mulS (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    wignerCorrS ψ x =
      mulS (conjS' (affS' x (1 / 2) (by norm_num) ψ)) (affS' x (-(1 / 2)) (by norm_num) ψ) := by
  ext y
  rw [wignerCorrS_apply, mulS_apply, conjS'_apply, affS'_apply, affS'_apply, wignerCorr]
  congr 3 <;> ring

/-- **Momentum moments of the Wigner function at fixed `x`.**
`∫ pᵇ W(x,p) dp = 2^{-b} ∑ⱼ C(b,j) conj((p̂ʲψ)(x)) (p̂^(b-j)ψ)(x)`. -/
theorem integral_momentum_pow_mul_wigner_at (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * wigner ħ ψ x p =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1),
        (b.choose j : ℂ) * (conj ((momOpS ħ ^ j) ψ x) * (momOpS ħ ^ (b - j)) ψ x) := by
  simp_rw [wigner_eq_fourierInv ħ]
  rw [integral_pow_mul_fourierInv ħ hħ, wignerCorrS_eq_mulS, momOpS_pow_mulS, sum_apply,
    mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [smul_apply, mulS_apply, momOpS_neg_pow_conj_affS, momOpS_neg_pow_affS,
    smul_apply, smul_apply, conjS'_apply, affS'_apply, affS'_apply]
  simp only [mul_zero, add_zero, smul_eq_mul]
  have hPow : ((1 / 2 : ℝ) : ℂ) ^ j * ((-(-(1 / 2)) : ℝ) : ℂ) ^ (b - j) = ((2 : ℂ) ^ b)⁻¹ := by
    rw [neg_neg, ← pow_add, Nat.add_sub_cancel' hj']
    push_cast
    rw [one_div, inv_pow]
  linear_combination ((b.choose j : ℂ) * (conj ((momOpS ħ ^ j) ψ x) *
    (momOpS ħ ^ (b - j)) ψ x)) * hPow

private lemma fourier_momOpS' (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (momOpS ħ ψ) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) * 𝓕 ψ ξ := by
  have hD : derivCLM ℂ ℂ ψ = ∂_{(1 : ℝ)} ψ := by
    ext x
    rw [derivCLM_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hS : momOpS ħ ψ = (-(Complex.I * ħ)) • ∂_{(1 : ℝ)} ψ := by
    rw [← hD]; rfl
  rw [hS, FourierTransform.fourier_smul, fourier_lineDerivOp_eq]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring_nf
  rw [smulLeftCLM_apply_apply (by fun_prop)]
  rw [Complex.real_smul]
  ring

private lemma fourier_momOpS_pow' (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) (ξ : ℝ) :
    𝓕 ((momOpS ħ ^ b) ψ) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * 𝓕 ψ ξ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [clm_pow_succ_apply, fourier_momOpS', ih, pow_succ']
    ring

/-- `p̂` is symmetric on Schwartz space: `⟨p̂φ, χ⟩ = ⟨φ, p̂χ⟩` (via Plancherel). -/
private lemma integral_conj_momOpS_mul (ħ : ℝ) (φ χ : 𝓢(ℝ, ℂ)) :
    ∫ x, conj (momOpS ħ φ x) * χ x = ∫ x, conj (φ x) * momOpS ħ χ x := by
  have h1 := integral_inner_fourier_fourier (momOpS ħ φ) χ
  have h2 := integral_inner_fourier_fourier φ (momOpS ħ χ)
  simp only [RCLike.inner_apply] at h1 h2
  calc ∫ x, conj (momOpS ħ φ x) * χ x = ∫ x, χ x * conj (momOpS ħ φ x) := by
        congr 1; funext x; ring
    _ = ∫ ξ, 𝓕 (momOpS ħ χ) ξ * conj (𝓕 φ ξ) := by
        rw [← h1]
        congr 1; funext ξ
        rw [fourier_momOpS', fourier_momOpS', map_mul, Complex.conj_ofReal]
        ring
    _ = ∫ x, conj (φ x) * momOpS ħ χ x := by
        rw [h2]; congr 1; funext x; ring

private lemma integral_conj_momOpS_pow_mul (ħ : ℝ) (j : ℕ) (φ χ : 𝓢(ℝ, ℂ)) :
    ∫ x, conj ((momOpS ħ ^ j) φ x) * χ x = ∫ x, conj (φ x) * (momOpS ħ ^ j) χ x := by
  induction j generalizing χ with
  | zero => simp
  | succ j ih =>
    rw [clm_pow_succ_apply, integral_conj_momOpS_mul, ih, ← clm_pow_succ_apply']

/-- Pointwise formula for the `p`-integral of a monomial symbol against `W`. -/
private lemma integral_mono_mul_wigner_at (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) (x : ℝ) :
    ∫ p : ℝ, (x : ℂ) ^ a * (p : ℂ) ^ b * wigner ħ ψ x p =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℂ) *
        (conj ((momOpS ħ ^ j) ψ x) * (posOpS ^ a) ((momOpS ħ ^ (b - j)) ψ) x) := by
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_momentum_pow_mul_wigner_at ħ hħ, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [posOpS_pow_apply]
  ring

private lemma pow_mul_wigner_eq (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) (x p : ℝ) :
    (p : ℂ) ^ b * wigner ħ ψ x p = ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
      𝓕⁻ ((momOpS (-ħ) ^ b) (wignerCorrS ψ x)) (p / (2 * Real.pi * ħ)) := by
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  rw [wigner_eq_fourierInv, fourierInv_momOpS_neg_pow, mul_div_cancel₀ _ hc.ne']
  ring

private lemma integrable_mono_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) (x : ℝ) :
    Integrable (fun p : ℝ => (x : ℂ) ^ a * (p : ℂ) ^ b * wigner ħ ψ x p) := by
  have hc : (2 * Real.pi * ħ) ≠ 0 := by positivity
  simp_rw [mul_assoc, pow_mul_wigner_eq ħ hħ ψ b x]
  exact (((𝓕⁻ ((momOpS (-ħ) ^ b) (wignerCorrS ψ x))).integrable.comp_div hc).const_mul _).const_mul _

private lemma integrable_integral_mono_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) :
    Integrable (fun x : ℝ => ∫ p : ℝ, (x : ℂ) ^ a * (p : ℂ) ^ b * wigner ħ ψ x p) := by
  simp_rw [integral_mono_mul_wigner_at ħ hħ ψ a b]
  exact (integrable_finsetSum _ fun j _ => (integrable_conj_mul _ _).const_mul _).const_mul _

private lemma integral_integral_mono_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) :
    ∫ x : ℝ, ∫ p : ℝ, (x : ℂ) ^ a * (p : ℂ) ^ b * wigner ħ ψ x p =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℂ) *
        ∫ x, conj ((momOpS ħ ^ j) ψ x) * (posOpS ^ a) ((momOpS ħ ^ (b - j)) ψ) x := by
  simp_rw [integral_mono_mul_wigner_at ħ hħ ψ a b]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (integrable_conj_mul _ _).const_mul _]
  simp_rw [integral_const_mul]

private lemma ccrWeylMono_swap_eq (ħ : ℝ) (a b : ℕ) :
    ccrWeylMono posOpS (momOpS ħ) a b =
      ((2 : ℂ) ^ b)⁻¹ • ∑ j ∈ range (b + 1),
        (b.choose j : ℂ) • (momOpS ħ ^ j * posOpS ^ a * momOpS ħ ^ (b - j)) := by
  rw [ccrWeylMono_eq_swap posOpS (momOpS ħ) (Complex.I * ħ) (posOpS_momOpS_commutator ħ)]
  rfl

private lemma integral_conj_mul_ccrWeylMono (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (a b : ℕ) :
    ∫ x, conj (ψ x) * ccrWeylMono posOpS (momOpS ħ) a b ψ x =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℂ) *
        ∫ x, conj ((momOpS ħ ^ j) ψ x) * (posOpS ^ a) ((momOpS ħ ^ (b - j)) ψ) x := by
  rw [ccrWeylMono_swap_eq]
  have hPt : ∀ x, conj (ψ x) * (((2 : ℂ) ^ b)⁻¹ • ∑ j ∈ range (b + 1),
      (b.choose j : ℂ) • (momOpS ħ ^ j * posOpS ^ a * momOpS ħ ^ (b - j))) ψ x =
      ((2 : ℂ) ^ b)⁻¹ * ∑ j ∈ range (b + 1), (b.choose j : ℂ) *
        (conj (ψ x) * (momOpS ħ ^ j) ((posOpS ^ a) ((momOpS ħ ^ (b - j)) ψ)) x) := by
    intro x
    rw [smul_apply, smul_apply, sum_apply, sum_apply,
      smul_eq_mul, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_apply, smul_apply, smul_eq_mul]
    have hT : ((momOpS ħ ^ j * posOpS ^ a * momOpS ħ ^ (b - j)) ψ) x =
        (momOpS ħ ^ j) ((posOpS ^ a) ((momOpS ħ ^ (b - j)) ψ)) x := rfl
    rw [hT]
    ring
  simp_rw [hPt]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (integrable_conj_mul _ _).const_mul _]
  simp_rw [integral_const_mul, integral_conj_momOpS_pow_mul]

private lemma ccrWeylQuant_monomial {A : Type*} [Ring A] [Algebra ℂ A] (X P : A)
    (s : Fin 2 →₀ ℕ) (r : ℂ) :
    ccrWeylQuant X P (MvPolynomial.monomial s r) = r • ccrWeylMono X P (s 0) (s 1) := by
  have hBasis : MvPolynomial.basisMonomials (Fin 2) ℂ s = MvPolynomial.monomial s 1 := by simp
  have hMono : (MvPolynomial.monomial s r : PhaseSym) =
      r • MvPolynomial.basisMonomials (Fin 2) ℂ s := by
    rw [hBasis, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hMono, map_smul, ccrWeylQuant, Module.Basis.constr_basis]

private lemma eval_monomial_two (s : Fin 2 →₀ ℕ) (r : ℂ) (x p : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (p : ℂ)] (MvPolynomial.monomial s r) =
      r * ((x : ℂ) ^ s 0 * (p : ℂ) ^ s 1) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

/-- **Weyl correspondence for Wigner functions.** For every polynomial symbol `f(x, p)`, the
phase-space average of `f` against the Wigner function of a Schwartz state is the expectation value
of the Weyl-ordered operator `Ŵ(f)` built from `x̂` and `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)`. -/
theorem integral_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p =
      ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x := by
  suffices hGood : (∀ x : ℝ, Integrable (fun p : ℝ =>
        MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p)) ∧
      Integrable (fun x : ℝ => ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) ∧
      ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p =
        ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x from hGood.2.2
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    simp_rw [eval_monomial_two, ccrWeylQuant_monomial, mul_assoc r]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · exact (integrable_mono_mul_wigner ħ hħ ψ (s 0) (s 1) x).const_mul r
    · simp_rw [integral_const_mul]
      exact (integrable_integral_mono_mul_wigner ħ hħ ψ (s 0) (s 1)).const_mul r
    · simp_rw [integral_const_mul]
      rw [integral_integral_mono_mul_wigner ħ hħ ψ,
        ← integral_conj_mul_ccrWeylMono, ← integral_const_mul]
      congr 1; funext x
      rw [smul_apply, smul_apply, smul_eq_mul]
      ring
  | add f g hf hg =>
    obtain ⟨hf1, hf2, hf3⟩ := hf
    obtain ⟨hg1, hg2, hg3⟩ := hg
    have hIn : ∀ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] (f + g) * wigner ħ ψ x p =
        (∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) +
          ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] g * wigner ħ ψ x p := by
      intro x
      simp_rw [map_add, add_mul]
      exact integral_add (hf1 x) (hg1 x)
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp_rw [map_add, add_mul]
      exact (hf1 x).add (hg1 x)
    · simp_rw [hIn]
      exact hf2.add hg2
    · simp_rw [hIn]
      rw [integral_add hf2 hg2, hf3, hg3, ← integral_add (integrable_conj_mul _ _)
        (integrable_conj_mul _ _)]
      congr 1; funext x
      rw [map_add, add_apply, add_apply]
      ring

private lemma pow_mul_integral_wigner_eq (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) (p : ℝ) :
    (p : ℂ) ^ n * ∫ x, wigner ħ ψ x p = ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
      (conj (𝓕 ψ (p / (2 * Real.pi * ħ))) * 𝓕 ((momOpS ħ ^ n) ψ) (p / (2 * Real.pi * ħ))) := by
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  rw [integral_wigner_position, fourier_momOpS_pow', mul_div_cancel₀ _ hc.ne', ← fourier_coe]
  push_cast
  rw [← Complex.mul_conj']
  ring

private lemma integrable_pow_mul_integral_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (fun p : ℝ => (p : ℂ) ^ n * ∫ x, wigner ħ ψ x p) := by
  have hc : (2 * Real.pi * ħ) ≠ 0 := by positivity
  simp_rw [pow_mul_integral_wigner_eq ħ hħ ψ n]
  exact ((integrable_conj_mul (𝓕 ψ) (𝓕 ((momOpS ħ ^ n) ψ))).comp_div hc).const_mul _

/-- **Momentum polynomials.** For every polynomial `K`, `∫ K(p) (∫ W dx) dp = ⟨ψ, K(p̂) ψ⟩`. -/
theorem integral_polynomial_momentum_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ))
    (K : Polynomial ℂ) :
    ∫ p : ℝ, K.eval (p : ℂ) * ∫ x, wigner ħ ψ x p =
      ∫ x, conj (ψ x) * Polynomial.aeval (momOpS ħ) K ψ x := by
  suffices hGood : Integrable (fun p : ℝ => K.eval (p : ℂ) * ∫ x, wigner ħ ψ x p) ∧
      ∫ p : ℝ, K.eval (p : ℂ) * ∫ x, wigner ħ ψ x p =
        ∫ x, conj (ψ x) * Polynomial.aeval (momOpS ħ) K ψ x from hGood.2
  induction K using Polynomial.induction_on' with
  | monomial n r =>
    simp_rw [Polynomial.eval_monomial, Polynomial.aeval_monomial, mul_assoc r]
    refine ⟨(integrable_pow_mul_integral_wigner ħ hħ ψ n).const_mul r, ?_⟩
    rw [integral_const_mul, integral_momentum_pow_mul_wigner ħ hħ ψ n, ← integral_const_mul]
    congr 1; funext x
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply,
      smul_apply, smul_eq_mul]
    ring
  | add f g hf hg =>
    refine ⟨?_, ?_⟩
    · simp_rw [Polynomial.eval_add, add_mul]
      exact hf.1.add hg.1
    · simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add hf.1 hg.1, hf.2, hg.2, ← integral_add (integrable_conj_mul _ _)
        (integrable_conj_mul _ _)]
      congr 1; funext x
      rw [map_add, add_apply, add_apply]
      ring

section Evolution

open Filter Topology Polynomial

/-- The correlation product `y ↦ conj φ(x + y/2) χ(x - y/2)` of two states. -/
private noncomputable def corrPair (x : ℝ) (φ χ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  mulS (conjS' (affS' x (1 / 2) (by norm_num) φ)) (affS' x (-(1 / 2)) (by norm_num) χ)

private lemma corrPair_apply (x : ℝ) (φ χ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    corrPair x φ χ y = conj (φ (x + 1 / 2 * y)) * χ (x + -(1 / 2) * y) := by
  rw [corrPair, mulS_apply, conjS'_apply, affS'_apply, affS'_apply]

/-- The phase `y ↦ e^{ipy/ħ}`. -/
private noncomputable def phaseFn (ħ p : ℝ) (y : ℝ) : ℂ :=
  Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)

private lemma phaseFn_temperate (ħ p : ℝ) : (phaseFn ħ p).HasTemperateGrowth := by
  have hEq : phaseFn ħ p =
      (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) ∘ (fun y : ℝ => p / ħ * y) := by
    funext y
    simp only [phaseFn, Function.comp_apply]
    congr 3
    ring
  rw [hEq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

private lemma norm_phaseFn (ħ p y : ℝ) : ‖phaseFn ħ p y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phaseFn (ħ p : ℝ) : Continuous (phaseFn ħ p) := by
  unfold phaseFn
  fun_prop

private lemma integral_mul_phaseFn (ħ p : ℝ) (G : 𝓢(ℝ, ℂ)) :
    ∫ y, G y * phaseFn ħ p y = 𝓕⁻ G (p / (2 * Real.pi * ħ)) := by
  rw [fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, phaseFn]
  rw [mul_comm]
  congr 3
  field_simp

private noncomputable def affCLM (a b : ℝ) (hb : b ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  compCLM ℂ (g := fun y : ℝ => a + b * y) (by fun_prop) (affine_upper' a b hb)

private lemma affCLM_apply (a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    affCLM a b hb φ = affS' a b hb φ := rfl

private noncomputable def wignerL (x : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (toLpCLM ℂ ℂ 2 volume).comp (affCLM x (1 / 2) (by norm_num))

private noncomputable def wignerR (ħ x p : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (toLpCLM ℂ ℂ 2 volume).comp
    ((smulLeftCLM ℂ (phaseFn ħ p)).comp (affCLM x (-(1 / 2)) (by norm_num)))

private lemma inner_wignerL_wignerR (ħ x p : ℝ) (φ χ : 𝓢(ℝ, ℂ)) :
    inner ℂ (wignerL x φ) (wignerR ħ x p χ) = 𝓕⁻ (corrPair x φ χ) (p / (2 * Real.pi * ħ)) := by
  rw [← integral_mul_phaseFn]
  simp only [wignerL, wignerR, ContinuousLinearMap.comp_apply, toLpCLM_apply, inner_toL2_toL2_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [RCLike.inner_apply, smulLeftCLM_apply_apply (phaseFn_temperate ħ p), affCLM_apply,
    corrPair_apply, affS'_apply, smul_eq_mul]
  ring

private lemma wignerCorrS_eq_corrPair (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    wignerCorrS ψ x = corrPair x ψ ψ := wignerCorrS_eq_mulS ψ x

private lemma wigner_eq_inner (ħ x p : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    wigner ħ φ x p =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * inner ℂ (wignerL x φ) (wignerR ħ x p φ) := by
  rw [inner_wignerL_wignerR, wigner_eq_fourierInv, wignerCorrS_eq_corrPair]

private lemma hasDerivAt_clm_path (T : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (ψ ψ' : ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 (ψ' t))) :
    HasDerivAt (fun s => T (ψ s)) (T (ψ' t)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((T.continuous.tendsto _).comp hDeriv).congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, slope_def_module]
  rw [← map_sub]
  exact (T.restrictScalars ℝ).map_smul _ _

/-- Time derivative of the Wigner function along a path differentiable in `𝓢(ℝ, ℂ)`. -/
private lemma hasDerivAt_wigner_time (ħ : ℝ) (ψ ψ' : ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 (ψ' t))) (x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ (corrPair x (ψ t) (ψ' t) + corrPair x (ψ' t) (ψ t)) (p / (2 * Real.pi * ħ))) t := by
  simp_rw [wigner_eq_inner]
  have hL := hasDerivAt_clm_path (wignerL x) ψ ψ' t hDeriv
  have hR := hasDerivAt_clm_path (wignerR ħ x p) ψ ψ' t hDeriv
  have h := (hL.inner ℂ hR).const_mul (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹)
  convert h using 2
  rw [fourierInv_add, add_apply, inner_wignerL_wignerR, inner_wignerL_wignerR]

/-! Position derivative by differentiation under the integral sign. -/

private lemma schwartz_bound (φ : 𝓢(ℝ, ℂ)) : ∃ B, 0 ≤ B ∧ ∀ z : ℝ, ‖φ z‖ ≤ B * (1 + z ^ 2)⁻¹ := by
  obtain ⟨C0, hC0pos, hC0⟩ := φ.decay 0 0
  obtain ⟨C2, hC2pos, hC2⟩ := φ.decay 2 0
  refine ⟨C0 + C2, by positivity, fun z => ?_⟩
  have h0 := hC0 z
  have h2 := hC2 z
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h0 h2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (φ z)]

private lemma inv_one_add_sq_le (x0 x' w : ℝ) (hx : |x' - x0| < 1) :
    (1 + (x' - w) ^ 2)⁻¹ ≤ 3 * (1 + (x0 - w) ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := abs_lt.mp hx
  nlinarith [sq_nonneg ((x0 - x') - (x' - w)), sq_nonneg (x' - w), h.1, h.2]

private noncomputable def wigF (ħ p : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x y : ℝ) : ℂ :=
  wignerCorr ψ x y * phaseFn ħ p y

private noncomputable def wigF' (ħ p : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x y : ℝ) : ℂ :=
  (conj (deriv (ψ : ℝ → ℂ) (x + y / 2)) * ψ (x - y / 2) +
    conj (ψ (x + y / 2)) * deriv (ψ : ℝ → ℂ) (x - y / 2)) * phaseFn ħ p y

private lemma hasDerivAt_wigF (ħ p : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    HasDerivAt (fun x' => wigF ħ p ψ x' y) (wigF' ħ p ψ x y) x := by
  have h1 : HasDerivAt (fun x' => ψ (x' + y / 2)) (deriv (ψ : ℝ → ℂ) (x + y / 2)) x :=
    HasDerivAt.comp_add_const x (y / 2) (ψ.differentiableAt (x := x + y / 2)).hasDerivAt
  have h2 : HasDerivAt (fun x' => ψ (x' - y / 2)) (deriv (ψ : ℝ → ℂ) (x - y / 2)) x :=
    HasDerivAt.comp_sub_const x (y / 2) (ψ.differentiableAt (x := x - y / 2)).hasDerivAt
  exact (h1.star.mul h2).mul_const (phaseFn ħ p y)

private lemma deriv_eq_derivCLM (ψ : 𝓢(ℝ, ℂ)) :
    deriv (ψ : ℝ → ℂ) = (derivCLM ℂ ℂ ψ : ℝ → ℂ) := funext fun z => by rw [derivCLM_apply]

/-- **Position derivative of the Wigner function** (differentiation under the integral sign):
`∂ₓW(x,p) = (2πħ)⁻¹ ∫ (conj ψ'(x+y/2) ψ(x-y/2) + conj ψ(x+y/2) ψ'(x-y/2)) e^{ipy/ħ} dy`. -/
theorem hasDerivAt_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    HasDerivAt (fun x' => wigner ħ ψ x' p)
      (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, (conj (deriv (ψ : ℝ → ℂ) (x + y / 2)) * ψ (x - y / 2) +
            conj (ψ (x + y / 2)) * deriv (ψ : ℝ → ℂ) (x - y / 2)) *
          Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)) x := by
  obtain ⟨B, hB0, hB⟩ := schwartz_bound ψ
  obtain ⟨B1, hB10, hB1⟩ := schwartz_bound (derivCLM ℂ ℂ ψ)
  have hB1' : ∀ z, ‖deriv (ψ : ℝ → ℂ) z‖ ≤ B1 := by
    intro z
    rw [deriv_eq_derivCLM]
    refine (hB1 z).trans ?_
    have : (1 + z ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z])
    nlinarith
  have hψc : Continuous (ψ : ℝ → ℂ) := ψ.continuous
  have hdc : Continuous (deriv (ψ : ℝ → ℂ)) := by
    rw [deriv_eq_derivCLM]; exact (derivCLM ℂ ℂ ψ).continuous
  have hFc : ∀ x', Continuous (wigF ħ p ψ x') := by
    intro x'
    unfold wigF wignerCorr
    have := continuous_phaseFn ħ p
    fun_prop
  have hF'c : Continuous (wigF' ħ p ψ x) := by
    unfold wigF'
    have := continuous_phaseFn ħ p
    fun_prop
  set bound : ℝ → ℝ := fun y =>
    B1 * B * (3 * (1 + (x - y / 2) ^ 2)⁻¹) + B * (3 * (1 + (x + y / 2) ^ 2)⁻¹) * B1 with hbound
  have hInt1 : Integrable (fun y : ℝ => (1 + (x - y / 2) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_left x).comp_div two_ne_zero
  have hInt2 : Integrable (fun y : ℝ => (1 + (x + y / 2) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_add_left x).comp_div two_ne_zero
  have hBoundInt : Integrable bound :=
    ((hInt1.const_mul 3).const_mul (B1 * B)).add (((hInt2.const_mul 3).const_mul B).mul_const B1)
  have hF0 : Integrable (wigF ħ p ψ x) := by
    refine ((corrPair x ψ ψ).integrable.norm).mono' (hFc x).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [wigF, norm_mul, norm_phaseFn, mul_one, corrPair_apply, wignerCorr]
    apply le_of_eq
    congr 3 <;> ring_nf
  have hKey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (x₀ := x) (F := wigF ħ p ψ) (F' := wigF' ħ p ψ) (bound := bound)
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' => (hFc x').aestronglyMeasurable) hF0
    hF'c.aestronglyMeasurable
    (Eventually.of_forall fun y x' hx' => by
      have hx : |x' - x| < 1 := by simpa [Real.dist_eq] using hx'
      have hA := inv_one_add_sq_le x x' (y / 2) hx
      have hA' := inv_one_add_sq_le x x' (-(y / 2)) hx
      simp only [sub_neg_eq_add] at hA'
      rw [wigF', norm_mul, norm_phaseFn, mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have e1 := hB1' (x' + y / 2)
      have e2 := hB (x' - y / 2)
      have e3 := hB (x' + y / 2)
      have e4 := hB1' (x' - y / 2)
      have hp1 : 0 ≤ (1 + (x' - y / 2) ^ 2)⁻¹ := by positivity
      have hp2 : 0 ≤ (1 + (x' + y / 2) ^ 2)⁻¹ := by positivity
      calc ‖deriv (ψ : ℝ → ℂ) (x' + y / 2)‖ * ‖ψ (x' - y / 2)‖ +
            ‖ψ (x' + y / 2)‖ * ‖deriv (ψ : ℝ → ℂ) (x' - y / 2)‖
          ≤ B1 * (B * (1 + (x' - y / 2) ^ 2)⁻¹) + B * (1 + (x' + y / 2) ^ 2)⁻¹ * B1 := by
            gcongr
        _ ≤ bound y := by
            simp only [hbound]
            nlinarith [mul_le_mul_of_nonneg_left hA (mul_nonneg hB10 hB0),
              mul_le_mul_of_nonneg_left hA' (mul_nonneg hB0 hB10)])
    hBoundInt
    (Eventually.of_forall fun y x' _ => hasDerivAt_wigF ħ p ψ x' y)
  have hW : (fun x' => wigner ħ ψ x' p) =
      fun x' => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ y, wigF ħ p ψ x' y := rfl
  rw [hW]
  exact hKey.2.const_mul (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹)

private lemma hasDerivAt_wigner_position_corr (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    HasDerivAt (fun x' => wigner ħ ψ x' p)
      (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ (corrPair x (derivCLM ℂ ℂ ψ) ψ + corrPair x ψ (derivCLM ℂ ℂ ψ))
          (p / (2 * Real.pi * ħ))) x := by
  refine (hasDerivAt_wigner_position ħ ψ x p).congr_deriv ?_
  rw [← integral_mul_phaseFn]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [add_apply, corrPair_apply, corrPair_apply, ← deriv_eq_derivCLM,
    show x + 1 / 2 * y = x + y / 2 by ring, show x + -(1 / 2) * y = x - y / 2 by ring]
  rfl

/-! Momentum derivatives of the Wigner function. -/

private lemma hasDerivAt_fourierInv_div (ħ : ℝ) (hħ : ħ ≠ 0) (h : 𝓢(ℝ, ℂ)) (p : ℝ) :
    HasDerivAt (fun p => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ h (p / (2 * Real.pi * ħ)))
      (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ (((Complex.I / ħ) • posOpS) h) (p / (2 * Real.pi * ħ))) p := by
  have hc : (2 * Real.pi * ħ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ
  have hDer : derivCLM ℂ ℂ (𝓕⁻ h) = ∂_{(1 : ℝ)} (𝓕⁻ h) := by
    ext z
    rw [derivCLM_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hSmul : smulLeftCLM ℂ (fun y : ℝ => inner ℝ y (1 : ℝ)) h = posOpS h := by
    ext z
    rw [smulLeftCLM_apply_apply (by fun_prop), posOpS_apply]
    simp [Complex.real_smul]
  have hD : ∀ ξ, deriv (⇑(𝓕⁻ h : 𝓢(ℝ, ℂ))) ξ =
      𝓕⁻ ((2 * Real.pi * Complex.I : ℂ) • posOpS h) ξ := by
    intro ξ
    rw [← derivCLM_apply ℂ, hDer, lineDerivOp_fourierInv_eq, hSmul]
  have hF : HasDerivAt (⇑(𝓕⁻ h : 𝓢(ℝ, ℂ))) (deriv (⇑(𝓕⁻ h : 𝓢(ℝ, ℂ))) (p / (2 * Real.pi * ħ)))
      (p / (2 * Real.pi * ħ)) := (𝓕⁻ h).differentiableAt.hasDerivAt
  have hComp := (hF.scomp p ((hasDerivAt_id p).div_const (2 * Real.pi * ħ))).const_mul
    (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹)
  refine hComp.congr_deriv ?_
  rw [hD, smul_apply, fourierInv_smul, fourierInv_smul, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  field_simp

private lemma iteratedDeriv_fourierInv_div (ħ : ℝ) (hħ : ħ ≠ 0) (k : ℕ) (h : 𝓢(ℝ, ℂ)) :
    iteratedDeriv k (fun p => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ h (p / (2 * Real.pi * ħ))) =
      fun p => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ ((((Complex.I / ħ) • posOpS) ^ k) h) (p / (2 * Real.pi * ħ)) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', funext fun p => (hasDerivAt_fourierInv_div ħ hħ h p).deriv, ih]
    funext p
    rw [clm_pow_succ_apply']

/-- **Momentum derivatives of the Wigner function:**
`∂ₚᵏ W(x,p) = (2πħ)⁻¹ 𝓕⁻[(iy/ħ)ᵏ C_x](p / 2πħ)`, with `C_x` the correlation. -/
theorem iteratedDeriv_wigner_momentum (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) (k : ℕ)
    (p : ℝ) :
    iteratedDeriv k (fun p' => wigner ħ ψ x p') p =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        𝓕⁻ ((((Complex.I / ħ) • posOpS) ^ k) (wignerCorrS ψ x)) (p / (2 * Real.pi * ħ)) := by
  have hFun : (fun p' => wigner ħ ψ x p') =
      fun p' => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ (wignerCorrS ψ x) (p' / (2 * Real.pi * ħ)) :=
    funext (wigner_eq_fourierInv ħ ψ x)
  rw [hFun, iteratedDeriv_fourierInv_div ħ hħ]

private lemma momMul_pow_apply (ħ : ℝ) (k : ℕ) (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    ((((Complex.I / ħ) • posOpS) ^ k) g) y = (Complex.I / ħ * y) ^ k * g y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_succ_apply, smul_apply, smul_apply, posOpS_apply, ih,
      smul_eq_mul, pow_succ]
    ring

/-! The Schrödinger generator and the Moyal identity. -/

private lemma aeval_posOpS_apply (P : Polynomial ℂ) (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    (Polynomial.aeval posOpS P) φ z = P.eval (z : ℂ) * φ z := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_apply, add_apply, hf, hg, Polynomial.eval_add]
    ring
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_apply, smul_apply, posOpS_pow_apply,
      smul_eq_mul]
    ring

private lemma eval_map_ofReal (V : Polynomial ℝ) (z : ℝ) :
    (V.map (algebraMap ℝ ℂ)).eval (z : ℂ) = ((V.eval z : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]

private lemma schrodingerHam_apply (ħ m : ℝ) (V : Polynomial ℝ) (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    schrodingerHam ħ m V φ z =
      ((2 * m : ℝ) : ℂ)⁻¹ * (-(Complex.I * ħ)) ^ 2 * derivCLM ℂ ℂ (derivCLM ℂ ℂ φ) z +
        ((V.eval z : ℝ) : ℂ) * φ z := by
  have hP : (momOpS ħ ^ 2) φ = (-(Complex.I * ħ)) ^ 2 • derivCLM ℂ ℂ (derivCLM ℂ ℂ φ) := by
    rw [pow_two, momOpS]
    change (-(Complex.I * ħ)) • derivCLM ℂ ℂ ((-(Complex.I * ħ)) • derivCLM ℂ ℂ φ) = _
    rw [map_smul, smul_smul, pow_two]
  rw [schrodingerHam, add_apply, smul_apply, add_apply,
    smul_apply, hP, smul_apply, aeval_posOpS_apply, eval_map_ofReal, smul_eq_mul, smul_eq_mul]
  ring

private lemma derivCLM_affS (a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    derivCLM ℂ ℂ (affS' a b hb φ) = (b : ℂ) • affS' a b hb (derivCLM ℂ ℂ φ) := by
  ext y
  have hFun : (affS' a b hb φ : ℝ → ℂ) = fun y => φ (a + b * y) := funext (affS'_apply a b hb φ)
  rw [derivCLM_apply, smul_apply, affS'_apply, derivCLM_apply, hFun,
    (hasDerivAt_affine a b y φ).deriv, smul_eq_mul]

private lemma derivCLM_conj_affS (a b : ℝ) (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    derivCLM ℂ ℂ (conjS' (affS' a b hb φ)) = (b : ℂ) • conjS' (affS' a b hb (derivCLM ℂ ℂ φ)) := by
  ext y
  have hFun : (conjS' (affS' a b hb φ) : ℝ → ℂ) = fun y => star (φ (a + b * y)) := rfl
  rw [derivCLM_apply, smul_apply, conjS'_apply, affS'_apply, derivCLM_apply, hFun,
    (hasDerivAt_affine a b y φ).star.deriv, smul_eq_mul]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal]

private lemma derivCLM_mulS (u v : 𝓢(ℝ, ℂ)) :
    derivCLM ℂ ℂ (mulS u v) = mulS (derivCLM ℂ ℂ u) v + mulS u (derivCLM ℂ ℂ v) := by
  ext y
  have hFun : (mulS u v : ℝ → ℂ) = fun y => u y * v y := funext (mulS_apply u v)
  have h : HasDerivAt (fun y => u y * v y)
      (deriv (u : ℝ → ℂ) y * v y + u y * deriv (v : ℝ → ℂ) y) y :=
    (u.differentiableAt (x := y)).hasDerivAt.mul (v.differentiableAt (x := y)).hasDerivAt
  rw [add_apply, mulS_apply, mulS_apply, derivCLM_apply, derivCLM_apply, derivCLM_apply, hFun,
    h.deriv]

private lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- Exact Taylor expansion of `V(x + w) - V(x - w)` for a polynomial: only odd terms survive. -/
private lemma eval_add_sub_eval_sub (V : Polynomial ℝ) (x w : ℝ) :
    V.eval (x + w) - V.eval (x - w) =
      ∑ j ∈ range (V.natDegree + 1), 2 * (hasseDeriv (2 * j + 1) V).eval x * w ^ (2 * j + 1) := by
  have hT : ∀ v : ℝ, V.eval (x + v) =
      ∑ i ∈ range (2 * (V.natDegree + 1)), (hasseDeriv i V).eval x * v ^ i := by
    intro v
    rw [show x + v = v + x by ring, ← taylor_eval,
      eval_eq_sum_range' (n := 2 * (V.natDegree + 1)) (by rw [natDegree_taylor]; omega)]
    simp_rw [taylor_coeff]
  rw [sub_eq_add_neg x w, hT, hT, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [sum_range_two_mul (fun i => (hasseDeriv i V).eval x * (w ^ i - (-w) ^ i))]
  refine sum_congr rfl fun j _ => ?_
  rw [Even.neg_pow (even_two_mul j), Odd.neg_pow (odd_two_mul_add_one j)]
  ring

private lemma sum_odd_taylor (ħ : ℝ) (hħ : ħ ≠ 0) (V : Polynomial ℝ) (x y : ℝ) :
    ∑ j ∈ range (V.natDegree + 1),
        (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
          (Complex.I / ħ * y) ^ (2 * j + 1) =
      Complex.I / ħ *
        ((V.eval (x + 1 / 2 * y) - V.eval (x + -(1 / 2) * y) : ℝ) : ℂ) := by
  rw [show x + -(1 / 2) * y = x - 1 / 2 * y by ring, eval_add_sub_eval_sub]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hSq : (Complex.I / ħ * y) ^ 2 * (-((ħ : ℂ) ^ 2 / 4)) = (1 / 2 * (y : ℂ)) ^ 2 := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hPow : (Complex.I / ħ * y) ^ (2 * j + 1) * (-((ħ : ℂ) ^ 2 / 4)) ^ j =
      Complex.I / ħ * y * (1 / 2 * (y : ℂ)) ^ (2 * j) := by
    rw [pow_succ, pow_mul, pow_mul, ← hSq, mul_pow]
    ring
  linear_combination (((hasseDeriv (2 * j + 1) V).eval x : ℝ) : ℂ) * hPow

/-- The Moyal identity at the level of correlations: for `iħ χ = Ĥ φ`,
`C[φ,χ] + C[χ,φ] = -(1/m) iħ ∂_y C_x + ∑ₖ odd …`. -/
private lemma moyal_correlation_identity (ħ m : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (V : Polynomial ℝ)
    (φ χ : 𝓢(ℝ, ℂ)) (hSchr : (Complex.I * ħ) • χ = schrodingerHam ħ m V φ) (x : ℝ) :
    corrPair x φ χ + corrPair x χ φ =
      (-((m : ℂ)⁻¹)) • momOpS (-ħ)
          (corrPair x (derivCLM ℂ ℂ φ) φ + corrPair x φ (derivCLM ℂ ℂ φ)) +
        ∑ j ∈ range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) •
            (((Complex.I / ħ) • posOpS) ^ (2 * j + 1)) (corrPair x φ φ) := by
  have hIħ : Complex.I * (ħ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hħ)
  have hχ : χ = (Complex.I * ħ)⁻¹ • schrodingerHam ħ m V φ := by
    rw [← hSchr, smul_smul, inv_mul_cancel₀ hIħ, one_smul]
  have hQ : momOpS (-ħ) = (Complex.I * ħ) • derivCLM ℂ ℂ := by
    rw [momOpS]
    congr 1
    push_cast
    ring
  rw [hQ]
  simp only [corrPair, smul_apply, map_add, derivCLM_mulS, derivCLM_affS,
    derivCLM_conj_affS]
  ext y
  simp only [add_apply, smul_apply, mulS_apply, conjS'_apply, affS'_apply, sum_apply, smul_eq_mul,
    momMul_pow_apply]
  simp_rw [← mul_assoc]
  rw [← sum_mul, ← sum_mul]
  have hTay := sum_odd_taylor ħ hħ V x y
  rw [hχ]
  simp only [smul_apply, schrodingerHam_apply, smul_eq_mul]
  rw [show ∑ j ∈ range (V.natDegree + 1),
      (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
        (Complex.I / ħ * y) ^ (2 * j + 1) = _ from hTay]
  simp only [map_mul, map_add, map_inv₀, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma fourierInv_sum_smul (s : Finset ℕ) (c : ℕ → ℂ) (G : ℕ → 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕⁻ (∑ j ∈ s, c j • G j) ξ = ∑ j ∈ s, c j * 𝓕⁻ (G j) ξ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, fourierInv_add, add_apply, fourierInv_smul, smul_apply, ih,
      smul_eq_mul]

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
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hc : 2 * Real.pi * ħ ≠ 0 := by positivity
  refine (hasDerivAt_wigner_time ħ ψ ψ' t hDeriv x p).congr_deriv ?_
  rw [moyal_correlation_identity ħ m hħ0 hm V (ψ t) (ψ' t) hSchr x, fourierInv_add, add_apply,
    fourierInv_smul, smul_apply, fourierInv_momOpS_neg, fourierInv_sum_smul,
    (hasDerivAt_wigner_position_corr ħ (ψ t) x p).deriv, mul_div_cancel₀ _ hc, smul_eq_mul]
  simp_rw [iteratedDeriv_wigner_momentum ħ hħ0, wignerCorrS_eq_corrPair]
  rw [mul_add, mul_sum]
  push_cast
  congr 1
  · ring
  · refine sum_congr rfl fun j _ => ?_
    ring

end Evolution

end Coelestis.QuantumDynamics
