import Coelestis.Relativistic.FoldyWouthuysen
import Coelestis.Relativistic.X2CDecoupling
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# RQ-09 · Douglas–Kroll–Hess decoupling, second order (proof)

**Theory.** Douglas and Kroll (1974) and Hess (1986) decouple the electronic (upper, positive
energy) and positronic (lower) components of the Dirac Hamiltonian `D = c α·p + β m c² + V` by a
sequence of unitary transformations `U = ⋯ U₂ U₁ U₀`. The free-particle Foldy–Wouthuysen
transformation `U₀` (RQ-04) takes `D` to `β E + E₁ + O₁`, where `E = E_p` is the free relativistic
energy, `E₁` is an *even* operator (it commutes with `β`, i.e. it is block-diagonal) and `O₁` is an
*odd* operator (it anticommutes with `β`, i.e. it couples the blocks); both are of first order in
the potential `V`. Each later step `U_k` is a unitary built from an anti-Hermitian odd generator
`W_k` of order `V^k`, for instance `U = exp(W)` or the square-root form `U = √(1 + W²) + W`.
`W₁` is fixed by requiring that the odd term of first order disappear:
`[W₁, β E] = −O₁`, equivalently `β (W₁ E + E W₁) = O₁`; in a basis where `E` and `β` are diagonal
this is the familiar momentum-space formula `W₁(i, j) = (β O₁)(i, j) / (E_i + E_j)`. The
second-order DKH Hamiltonian is the even operator
`H_DKH2 = β E + E₁ + ½ [W₁, O₁]`.

**How the orders are counted.** The potential is multiplied by a real coupling `t`, and every
operator family becomes a formal power series in `t` with coefficients in an operator algebra `A`
(Mathlib's `PowerSeries A`); "order `V^k`" means "coefficient of `t^k`". The starting
Hamiltonian is `H(t) = β E + t (E₁ + O₁)` (`dkhStartHamiltonian`). The adjoint of a series is
taken coefficientwise (`psAdjoint`, legitimate because `t` is real). A parametrization of
`U₁` is any series with `U₁ = 1 + t W₁ + t² ½ W₁² + O(t³)`; exponential, square-root and every
other unitary parametrization `Σ a_k (t W₁)^k` agree to this order, and the theorems use only
these three coefficients, so DKH2 does not depend on the parametrization. The second step
`U₂ = 1 + t² W₂ + O(t³)` removes the remaining odd term of second order.

**Which version.** Algebraic, to second order, in an arbitrary ring `A` with an involution
`star` and real scalars (`[Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]`): bounded
operators, `n × n` complex matrices, or any C*-algebra. `β` is any element with `β β = 1`
(where needed), `E`, `E₁` even, `O₁` odd. The existence of `W₁` is proved in the finite matrix
version (`Matrix ι ι 𝕜` with `E`, `β` diagonal and `E > 0`). The free step reuses the
`4 × 4` Dirac-representation matrices and the free FW unitary of RQ-02/RQ-04 at a single
momentum `p`.

**Statements.**
1. Even/odd splitting: `x = even(x) + odd(x)` with `even(x) = ½(x + βxβ)` even and
   `odd(x) = ½(x − βxβ)` odd (for `β² = 1`).
2. Free step (RQ-04 reused): for every `4 × 4` matrix `V`,
   `U₀ (H(p) + V) U₀ᴴ = β E_p + even(U₀VU₀ᴴ) + odd(U₀VU₀ᴴ)`, with `β E_p` even.
3. For odd `W`, the DKH condition `W (βE) − (βE) W = −O` is equivalent to
   `β (W E + E W) = O`. In a finite basis with `β = diag(±1)`, `E = diag(e)`, `e > 0`, and odd
   Hermitian `O`, the matrix `W_{ij} = (βO)_{ij}/(e_i + e_j)` (`dkhGenerator`) is odd,
   anti-Hermitian and solves it.
4. Parametrizations: for `U = Σ a_k (tW)^k` with `a₀ = a₁ = 1` and anti-Hermitian `W` with
   `W² ≠ 0`, the order-`t²` part of `U U†` vanishes iff `a₂ = ½`. The exponential series is
   unitary and has coefficients `1, W, ½W²`. The square-root form `U = S + tW`, with `S` a
   Hermitian series commuting with `W`, `S² = 1 + t²W²`, `S(0) = 1`, is unitary and has the same
   three coefficients.
5. First order: the `t`-coefficient of `U₁ H U₁†` is `E₁ + (O₁ + W₁(βE) − (βE)W₁)`; under the
   DKH condition it is the even `E₁`.
6. Second order: under the DKH condition and `U₁ = 1 + tW₁ + t²½W₁² + …`, the `t²`-coefficient of
   `U₁ H U₁†` is `[W₁, E₁] + ½[W₁, O₁]`, whose first term is odd and second even.
7. Main theorem (DKH2): after `U₂ = 1 + t²W₂ + …` with `[W₂, βE] = −[W₁, E₁]`, the coefficients of
   `U₂U₁ H U₁†U₂†` up to `t²` are `βE`, `E₁`, `½[W₁, O₁]`, all even, and their sum is `H_DKH2`.
8. Link to X2C (RQ-10): if a unitary `U` decouples so that its electronic columns span the graph of
   `X` (`Uᴴ [1; 0] = [1; X] G`), then the upper block of `U D Uᴴ` has the same spectrum as the X2C
   Hamiltonian `h₊` of RQ-10. An exactly decoupling DKH transformation selecting the X2C
   electronic subspace therefore reproduces the X2C electronic spectrum.

**Not covered here.** Convergence of the DKH series and the existence of an exactly decoupling
DKH limit (in item 8 the decoupling unitary is a hypothesis); the explicit kinematic factors
`A_p`, `R_p` in `E₁ = A(V + RVR)A`, `O₁ = βA(RV − VR)A`; orders beyond two (DKH3 and higher, where
parametrizations start to differ in their intermediate steps); Hermiticity of the truncated
Hamiltonians; the infinite-dimensional Dirac operator with a Coulomb potential (domain issues,
Brown–Ravenhall); picture change of other operators; the existence of `W₂` (same Sylvester form as
item 3, not stated separately); a physical potential in the free step (at one momentum `p`, `V` is
just a `4 × 4` matrix, whereas a real potential couples different momenta, which the
abstract algebra of items 3–7 covers).

This file holds the proofs of `CoelestisStatements/Relativistic/DouglasKrollHess.lean`, under the
same names.

Catalogue id RQ-09.
-/

namespace Coelestis.Relativistic

open Matrix

section Parity

variable {A : Type*} [Ring A]

/-- `x` is even with respect to `β` (block-diagonal): `β x = x β`. -/
def IsBetaEven (β x : A) : Prop := β * x = x * β

/-- `x` is odd with respect to `β` (block off-diagonal): `β x = −x β`. -/
def IsBetaOdd (β x : A) : Prop := β * x = -(x * β)

/-- **DKH condition, Sylvester form.** For an odd generator `W`,
`W (βE) − (βE) W = −O` iff `β (W E + E W) = O`. -/
theorem dkh_condition_iff {β E O W : A} (hW : IsBetaOdd β W) :
    W * (β * E) - (β * E) * W = -O ↔ β * (W * E + E * W) = O := by
  have hWβ : W * β = -(β * W) := by rw [hW, neg_neg]
  have key : W * (β * E) - (β * E) * W = -(β * (W * E + E * W)) := by
    rw [← mul_assoc, hWβ]; noncomm_ring
  rw [key, neg_inj]

variable [Algebra ℝ A]

/-- The even part `½ (x + β x β)`. -/
noncomputable def betaEvenPart (β x : A) : A := (1 / 2 : ℝ) • (x + β * x * β)

/-- The odd part `½ (x − β x β)`. -/
noncomputable def betaOddPart (β x : A) : A := (1 / 2 : ℝ) • (x - β * x * β)

/-- **Even/odd splitting.** `x = even(x) + odd(x)`. -/
theorem betaEvenPart_add_betaOddPart (β x : A) : betaEvenPart β x + betaOddPart β x = x := by
  simp only [betaEvenPart, betaOddPart]
  module

/-- The even part is even when `β² = 1`. -/
theorem isBetaEven_betaEvenPart {β : A} (hβ : β * β = 1) (x : A) :
    IsBetaEven β (betaEvenPart β x) := by
  have h1 : β * (β * x * β) = x * β := by rw [← mul_assoc, ← mul_assoc, hβ, one_mul]
  have h2 : β * x * β * β = β * x := by rw [mul_assoc, hβ, mul_one]
  simp only [IsBetaEven, betaEvenPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1, h2,
    add_comm]

/-- The odd part is odd when `β² = 1`. -/
theorem isBetaOdd_betaOddPart {β : A} (hβ : β * β = 1) (x : A) :
    IsBetaOdd β (betaOddPart β x) := by
  have h1 : β * (β * x * β) = x * β := by rw [← mul_assoc, ← mul_assoc, hβ, one_mul]
  have h2 : β * x * β * β = β * x := by rw [mul_assoc, hβ, mul_one]
  simp only [IsBetaOdd, betaOddPart, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h1, h2,
    ← smul_neg, neg_sub]

/-- Parities of the second-order terms: `[W₁, E₁]` is odd and `½ [W₁, O₁]` is even. -/
theorem dkh_coeff_two_parity {β E₁ O₁ W₁ : A} (hE₁ : IsBetaEven β E₁) (hO₁ : IsBetaOdd β O₁)
    (hW₁ : IsBetaOdd β W₁) :
    IsBetaOdd β (W₁ * E₁ - E₁ * W₁) ∧ IsBetaEven β ((1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁)) := by
  unfold IsBetaEven IsBetaOdd at *
  have e1 : β * W₁ * E₁ = -(W₁ * E₁ * β) := by rw [hW₁, neg_mul, mul_assoc, hE₁]; noncomm_ring
  have e2 : β * E₁ * W₁ = -(E₁ * W₁ * β) := by rw [hE₁, mul_assoc, hW₁]; noncomm_ring
  have e3 : β * W₁ * O₁ = W₁ * O₁ * β := by rw [hW₁, neg_mul, mul_assoc, hO₁]; noncomm_ring
  have e4 : β * O₁ * W₁ = O₁ * W₁ * β := by rw [hO₁, neg_mul, mul_assoc, hW₁]; noncomm_ring
  constructor
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, e1, e2]; noncomm_ring
  · rw [mul_smul_comm, smul_mul_assoc, mul_sub, ← mul_assoc, ← mul_assoc, e3, e4, sub_mul]

end Parity

section FreeStep

/-- **Free step (RQ-04 reused).** At one momentum `p`, the free Foldy–Wouthuysen unitary `U₀`
takes `H(p) + V` to `β E_p + even(U₀VU₀ᴴ) + odd(U₀VU₀ᴴ)`; `β E_p` is even. -/
theorem dkh_freeParticle_step {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (V : Matrix (Fin 4) (Fin 4) ℂ) :
    foldyWouthuysen c m p * (diracHamiltonian c m p + V) * (foldyWouthuysen c m p)ᴴ =
        diracBeta * ((diracEnergy c m p : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) +
          betaEvenPart diracBeta (foldyWouthuysen c m p * V * (foldyWouthuysen c m p)ᴴ) +
          betaOddPart diracBeta (foldyWouthuysen c m p * V * (foldyWouthuysen c m p)ᴴ) ∧
      IsBetaEven diracBeta
        (diracBeta * ((diracEnergy c m p : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) ∧
      IsBetaEven diracBeta
        (betaEvenPart diracBeta (foldyWouthuysen c m p * V * (foldyWouthuysen c m p)ᴴ)) ∧
      IsBetaOdd diracBeta
        (betaOddPart diracBeta (foldyWouthuysen c m p * V * (foldyWouthuysen c m p)ᴴ)) := by
  have hβ := diracBeta_mul_self
  have hU : foldyWouthuysen c m p * (diracHamiltonian c m p + V) * (foldyWouthuysen c m p)ᴴ =
      (diracEnergy c m p : ℂ) • diracBeta +
        foldyWouthuysen c m p * V * (foldyWouthuysen c m p)ᴴ := by
    rw [mul_add, add_mul, foldyWouthuysen_conj_diracHamiltonian hm hc]
  refine ⟨?_, ?_, isBetaEven_betaEvenPart hβ _, isBetaOdd_betaOddPart hβ _⟩
  · rw [hU, add_assoc, betaEvenPart_add_betaOddPart, mul_smul_comm, mul_one]
  · simp only [IsBetaEven, mul_smul_comm, smul_mul_assoc, mul_one]

end FreeStep

section Generator

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The first-order DKH generator in a basis where `E = diag(e)`:
`W_{ij} = M_{ij} / (e_i + e_j)`, used with `M = β O₁`. -/
noncomputable def dkhGenerator (e : ι → ℝ) (M : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => M i j / ((e i + e j : ℝ) : 𝕜)

/-- **Existence of the first-order generator** in a finite basis with `β = diag(s)`, `s_i = ±1`,
`E = diag(e)`, `e_i > 0`, and `O₁` odd and Hermitian: `W₁ = dkhGenerator e (β O₁)` is odd,
anti-Hermitian and satisfies the DKH condition `W₁ (βE) − (βE) W₁ = −O₁`. -/
theorem dkhGenerator_spec (s e : ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∀ i, 0 < e i)
    (O : Matrix ι ι 𝕜) (hOodd : IsBetaOdd (diagonal fun i => (s i : 𝕜)) O)
    (hOherm : O.IsHermitian) :
    IsBetaOdd (diagonal fun i => (s i : 𝕜))
        (dkhGenerator e (diagonal (fun i => (s i : 𝕜)) * O)) ∧
      star (dkhGenerator e (diagonal (fun i => (s i : 𝕜)) * O)) =
        -dkhGenerator e (diagonal (fun i => (s i : 𝕜)) * O) ∧
      dkhGenerator e (diagonal (fun i => (s i : 𝕜)) * O) *
            (diagonal (fun i => (s i : 𝕜)) * diagonal (fun i => (e i : 𝕜))) -
          (diagonal (fun i => (s i : 𝕜)) * diagonal (fun i => (e i : 𝕜))) *
            dkhGenerator e (diagonal (fun i => (s i : 𝕜)) * O) = -O := by
  have hO : ∀ i j, (s i : 𝕜) * O i j = -(O i j * s j) := by
    intro i j
    have := congrFun (congrFun hOodd i) j
    simpa [diagonal_mul, mul_diagonal] using this
  have hss : ∀ i, (s i : 𝕜) * s i = 1 := by
    intro i; rcases hs i with h | h <;> simp [h]
  have hinv : ∀ i j, ((e i : 𝕜) + e j) * ((e i : 𝕜) + e j)⁻¹ = 1 := by
    intro i j
    apply mul_inv_cancel₀
    exact_mod_cast (add_pos (he i) (he j)).ne'
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [dkhGenerator, diagonal_mul, mul_diagonal, of_apply, Matrix.neg_apply]
    linear_combination ((s i : 𝕜) / ((e i + e j : ℝ) : 𝕜)) * hO i j
  · ext i j
    have hH : (starRingEnd 𝕜) (O j i) = O i j := by simpa using hOherm.apply i j
    simp only [dkhGenerator, Matrix.star_apply, of_apply, diagonal_mul, Matrix.neg_apply,
      star_div₀, star_mul', RCLike.star_def, RCLike.conj_ofReal, hH]
    push_cast
    linear_combination (((e i : 𝕜) + e j)⁻¹) * hO i j
  · ext i j
    simp only [dkhGenerator, diagonal_mul_diagonal, mul_diagonal, diagonal_mul, of_apply,
      Matrix.sub_apply, Matrix.neg_apply]
    push_cast
    linear_combination (((e i : 𝕜) + e j)⁻¹ * s j * e j) * hO i j
      + (-(O i j) * ((e i : 𝕜) + e j)⁻¹ * e j) * hss j
      + (-(e i : 𝕜) * O i j * ((e i : 𝕜) + e j)⁻¹) * hss i + (-(O i j)) * hinv i j

end Generator

section Series

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- Coefficientwise adjoint of a series in the real coupling `t`: `(Σ tᵏ Uₖ)† = Σ tᵏ Uₖ†`. -/
noncomputable def psAdjoint (U : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun k => star (PowerSeries.coeff k U)

/-- The DKH starting Hamiltonian after the free step, `H(t) = β E + t (E₁ + O₁)`. -/
noncomputable def dkhStartHamiltonian (β E E₁ O₁ : A) : PowerSeries A :=
  PowerSeries.C (β * E) + PowerSeries.C (E₁ + O₁) * PowerSeries.X

/-- A general DKH parametrization `U(t) = Σ_k a_k (t W)^k`. -/
noncomputable def dkhParam (a : ℕ → ℝ) (W : A) : PowerSeries A :=
  PowerSeries.mk fun k => a k • W ^ k

/-- The exponential parametrization `U(t) = exp(t W) = Σ_k (t W)^k / k!`. -/
noncomputable def dkhExp (W : A) : PowerSeries A :=
  dkhParam (fun k => ((Nat.factorial k : ℕ) : ℝ)⁻¹) W

/-- The second-order DKH Hamiltonian `H_DKH2 = β E + E₁ + ½ [W₁, O₁]`. -/
noncomputable def dkh2Hamiltonian (β E E₁ O₁ W₁ : A) : A :=
  β * E + E₁ + (1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁)

omit [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
private theorem coeff_mul_zero' (φ ψ : PowerSeries A) :
    PowerSeries.coeff 0 (φ * ψ) = PowerSeries.coeff 0 φ * PowerSeries.coeff 0 ψ := by
  simp [PowerSeries.coeff_mul]

omit [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
private theorem coeff_mul_one' (φ ψ : PowerSeries A) :
    PowerSeries.coeff 1 (φ * ψ) =
      PowerSeries.coeff 0 φ * PowerSeries.coeff 1 ψ +
        PowerSeries.coeff 1 φ * PowerSeries.coeff 0 ψ := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

omit [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
private theorem coeff_mul_two' (φ ψ : PowerSeries A) :
    PowerSeries.coeff 2 (φ * ψ) =
      PowerSeries.coeff 0 φ * PowerSeries.coeff 2 ψ +
        PowerSeries.coeff 1 φ * PowerSeries.coeff 1 ψ +
          PowerSeries.coeff 2 φ * PowerSeries.coeff 0 ψ := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, add_assoc]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem coeff_psAdjoint (U : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (psAdjoint U) = star (PowerSeries.coeff k U) :=
  PowerSeries.coeff_mk _ _

omit [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
private theorem coeff_dkhStartHamiltonian (β E E₁ O₁ : A) :
    PowerSeries.coeff 0 (dkhStartHamiltonian β E E₁ O₁) = β * E ∧
      PowerSeries.coeff 1 (dkhStartHamiltonian β E E₁ O₁) = E₁ + O₁ ∧
      PowerSeries.coeff 2 (dkhStartHamiltonian β E E₁ O₁) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [dkhStartHamiltonian, PowerSeries.coeff_succ_mul_X]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem psAdjoint_add (U V : PowerSeries A) :
    psAdjoint (U + V) = psAdjoint U + psAdjoint V := by
  ext k; simp [coeff_psAdjoint]

omit [Algebra ℝ A] [StarModule ℝ A] in
private theorem psAdjoint_C_mul_X (a : A) :
    psAdjoint (PowerSeries.C a * PowerSeries.X) = PowerSeries.C (star a) * PowerSeries.X := by
  ext k
  rcases k with _ | k
  · simp [coeff_psAdjoint]
  · simp only [coeff_psAdjoint, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]
    split_ifs <;> simp

omit [StarRing A] [StarModule ℝ A] in
private theorem coeff_dkhParam (a : ℕ → ℝ) (W : A) (k : ℕ) :
    PowerSeries.coeff k (dkhParam a W) = a k • W ^ k :=
  PowerSeries.coeff_mk _ _

/-- **Unitarity fixes the second coefficient.** For `U = Σ a_k (tW)^k` with `a₀ = a₁ = 1`,
anti-Hermitian `W` and `W² ≠ 0`, the `t²` part of `U U†` vanishes iff `a₂ = ½`
(the `t⁰` and `t¹` parts are `1` and `0` for every such `a`). -/
theorem dkhParam_unitary_coeff_two_iff (a : ℕ → ℝ) (W : A) (ha0 : a 0 = 1) (ha1 : a 1 = 1)
    (hW : star W = -W) (hW2 : W * W ≠ 0) :
    PowerSeries.coeff 0 (dkhParam a W * psAdjoint (dkhParam a W)) = 1 ∧
      PowerSeries.coeff 1 (dkhParam a W * psAdjoint (dkhParam a W)) = 0 ∧
      (PowerSeries.coeff 2 (dkhParam a W * psAdjoint (dkhParam a W)) = 0 ↔ a 2 = 1 / 2) := by
  have key : PowerSeries.coeff 2 (dkhParam a W * psAdjoint (dkhParam a W)) =
      (2 * a 2 - 1) • (W * W) := by
    simp only [coeff_mul_two', coeff_psAdjoint, coeff_dkhParam, ha0, ha1, star_smul,
      hW, star_trivial, pow_zero, pow_one, one_smul, star_one, pow_two, star_mul, neg_mul, mul_neg,
      neg_neg, one_mul, mul_one]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_mul_zero', coeff_psAdjoint, coeff_dkhParam, ha0, pow_zero, one_smul, star_one,
      one_mul]
  · rw [coeff_mul_one', coeff_psAdjoint, coeff_psAdjoint, coeff_dkhParam, coeff_dkhParam, ha0,
      ha1]
    simp only [pow_zero, pow_one, one_smul, star_one, hW, one_mul, mul_one, neg_add_cancel]
  · rw [key, smul_eq_zero]
    simp only [hW2, or_false]
    constructor <;> intro h <;> linarith

omit [StarRing A] [StarModule ℝ A] in
/-- **Exponential parametrization**: coefficients `1, W, ½ W²`. -/
theorem dkhExp_coeff (W : A) :
    PowerSeries.coeff 0 (dkhExp W) = 1 ∧ PowerSeries.coeff 1 (dkhExp W) = W ∧
      PowerSeries.coeff 2 (dkhExp W) = (1 / 2 : ℝ) • (W * W) := by
  simp only [dkhExp, coeff_dkhParam]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [pow_two]

/-- **Exponential parametrization is unitary**: `exp(tW) exp(tW)† = 1` for anti-Hermitian `W`. -/
theorem dkhExp_mul_psAdjoint (W : A) (hW : star W = -W) :
    dkhExp W * psAdjoint (dkhExp W) = 1 := by
  -- scalar identity `Σ_{i+j=n} (-1)^j / (i! j!) = [n = 0]`, from `exp(t) exp(-t) = 1`
  have hs : ∀ n : ℕ, ∑ p ∈ Finset.antidiagonal n,
      ((Nat.factorial p.1 : ℝ)⁻¹ * (Nat.factorial p.2 : ℝ)⁻¹ * (-1) ^ p.2) =
        if n = 0 then 1 else 0 := by
    intro n
    have h := congrArg (PowerSeries.coeff n)
      (PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) 1 (-1))
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      add_neg_cancel, one_pow, one_mul] at h
    have h' : ∑ p ∈ Finset.antidiagonal n,
        ((Nat.factorial p.1 : ℝ)⁻¹ * (Nat.factorial p.2 : ℝ)⁻¹ * (-1) ^ p.2) =
          0 ^ n * (algebraMap ℚ ℝ) (1 / (Nat.factorial n : ℚ)) := by
      rw [← h]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [map_div₀, map_one, map_natCast]
      ring
    rw [h']
    rcases n with _ | n <;> simp
  have hnegpow : ∀ j : ℕ, (-W) ^ j = ((-1 : ℝ) ^ j) • W ^ j := fun j => by
    rw [neg_pow, Algebra.smul_def, map_pow, map_neg, map_one]
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (dkhExp W) * PowerSeries.coeff p.2 (psAdjoint (dkhExp W)) =
        ((Nat.factorial p.1 : ℝ)⁻¹ * (Nat.factorial p.2 : ℝ)⁻¹ * (-1) ^ p.2) • W ^ n := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [dkhExp, coeff_psAdjoint, coeff_dkhParam, coeff_dkhParam, star_smul, star_trivial,
      star_pow, hW, hnegpow, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
      ← pow_add, hp]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hs n]
  split_ifs with h <;> simp [h]

omit [StarModule ℝ A] in
/-- **Square-root parametrization** `U = √(1 + t²W²) + tW`: if `S` is a Hermitian series with
`S(0) = 1`, commuting with `W`, and `S² = 1 + t²W²`, then `U = S + tW` is unitary and has
coefficients `1, W, ½ W²`. -/
theorem dkhSqrt_spec (W : A) (hW : star W = -W) (S : PowerSeries A)
    (hS0 : PowerSeries.coeff 0 S = 1) (hSadj : psAdjoint S = S)
    (hScomm : Commute S (PowerSeries.C W))
    (hSsq : S * S = 1 + PowerSeries.C (W * W) * PowerSeries.X ^ 2) :
    (S + PowerSeries.C W * PowerSeries.X) * psAdjoint (S + PowerSeries.C W * PowerSeries.X) = 1 ∧
      psAdjoint (S + PowerSeries.C W * PowerSeries.X) * (S + PowerSeries.C W * PowerSeries.X) =
        1 ∧
      PowerSeries.coeff 0 (S + PowerSeries.C W * PowerSeries.X) = 1 ∧
      PowerSeries.coeff 1 (S + PowerSeries.C W * PowerSeries.X) = W ∧
      PowerSeries.coeff 2 (S + PowerSeries.C W * PowerSeries.X) = (1 / 2 : ℝ) • (W * W) := by
  set T : PowerSeries A := PowerSeries.C W * PowerSeries.X with hTdef
  have hadj : psAdjoint (S + T) = S - T := by
    rw [psAdjoint_add, hSadj, hTdef, psAdjoint_C_mul_X, hW, map_neg, neg_mul, sub_eq_add_neg]
  have hST : S * T = T * S := by
    rw [hTdef, ← mul_assoc, hScomm.eq, mul_assoc, (PowerSeries.commute_X S).eq, mul_assoc]
  have hTT : T * T = PowerSeries.C (W * W) * PowerSeries.X ^ 2 := by
    rw [hTdef, mul_assoc, ← mul_assoc PowerSeries.X, PowerSeries.X_mul, map_mul]
    simp only [mul_assoc, pow_two]
  have hS1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hSsq
    rw [coeff_mul_one', hS0, one_mul, mul_one, map_add, PowerSeries.coeff_C_mul_X_pow,
      PowerSeries.coeff_one] at h
    norm_num at h
    have : PowerSeries.coeff 1 S =
        (1 / 2 : ℝ) • (PowerSeries.coeff 1 S + PowerSeries.coeff 1 S) := by
      module
    rw [this, h, smul_zero]
  have hS2 : PowerSeries.coeff 2 S = (1 / 2 : ℝ) • (W * W) := by
    have h := congrArg (PowerSeries.coeff 2) hSsq
    rw [coeff_mul_two', hS0, hS1, one_mul, mul_one, mul_zero, add_zero, map_add,
      PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_one] at h
    norm_num at h
    rw [← h]
    module
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hadj, add_mul, mul_sub, mul_sub, hST, hSsq, hTT]; abel
  · rw [hadj, sub_mul, mul_add, mul_add, hST, hSsq, hTT]; abel
  · rw [map_add, hS0, hTdef, PowerSeries.coeff_zero_mul_X, add_zero]
  · rw [map_add, hS1, hTdef, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_C, zero_add]
  · rw [map_add, hS2, hTdef, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]
    simp

omit [Algebra ℝ A] [StarModule ℝ A] in
/-- **First order.** For `U₁ = 1 + t W₁ + …` with anti-Hermitian `W₁`, the zeroth coefficient of
`U₁ H U₁†` is `β E` and the first is `E₁ + (O₁ + W₁(βE) − (βE)W₁)`: the odd term of first order is
`O₁ + [W₁, βE]`. -/
theorem dkh_coeff_one (β E E₁ O₁ W₁ : A) (U₁ : PowerSeries A)
    (hU0 : PowerSeries.coeff 0 U₁ = 1) (hU1 : PowerSeries.coeff 1 U₁ = W₁)
    (hW : star W₁ = -W₁) :
    PowerSeries.coeff 0 (U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁) = β * E ∧
      PowerSeries.coeff 1 (U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁) =
        E₁ + (O₁ + (W₁ * (β * E) - (β * E) * W₁)) := by
  obtain ⟨h0, h1, -⟩ := coeff_dkhStartHamiltonian β E E₁ O₁
  refine ⟨?_, ?_⟩
  · simp only [coeff_mul_zero', coeff_psAdjoint, hU0, h0, star_one, one_mul, mul_one]
  · simp only [coeff_mul_one', coeff_mul_zero', coeff_psAdjoint, hU0, hU1, h0, h1, star_one,
      one_mul, mul_one, hW]
    noncomm_ring

/-- **Second order of one DKH step.** If `U₁ = 1 + t W₁ + t² ½ W₁² + …` (any parametrization
agreeing to second order), `W₁` is anti-Hermitian and satisfies the DKH condition
`W₁(βE) − (βE)W₁ = −O₁`, then the `t²` coefficient of `U₁ H U₁†` is `[W₁, E₁] + ½ [W₁, O₁]`;
for odd `W₁`, `O₁` and even `E₁` the first term is odd and the second even. -/
theorem dkh_coeff_two (β E E₁ O₁ W₁ : A) (U₁ : PowerSeries A)
    (hU0 : PowerSeries.coeff 0 U₁ = 1) (hU1 : PowerSeries.coeff 1 U₁ = W₁)
    (hU2 : PowerSeries.coeff 2 U₁ = (1 / 2 : ℝ) • (W₁ * W₁)) (hW : star W₁ = -W₁)
    (hCond : W₁ * (β * E) - (β * E) * W₁ = -O₁) :
    PowerSeries.coeff 2 (U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁) =
      (W₁ * E₁ - E₁ * W₁) + (1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁) := by
  obtain ⟨h0, h1, h2⟩ := coeff_dkhStartHamiltonian β E E₁ O₁
  simp only [coeff_mul_two', coeff_mul_one', coeff_mul_zero', coeff_psAdjoint, hU0, hU1, hU2,
    h0, h1, h2, star_smul, star_mul, hW, star_one, star_trivial]
  have hO : O₁ = β * E * W₁ - W₁ * (β * E) := by
    rw [← neg_neg O₁, ← hCond]; abel
  subst hO
  simp only [smul_sub, mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
    mul_sub, sub_mul, mul_add, add_mul, mul_assoc, mul_zero, zero_add]
  module

/-- **DKH2 decoupling.** Let `E`, `E₁` be even and `O₁`, `W₁` odd, `W₁`, `W₂` anti-Hermitian,
`U₁ = 1 + t W₁ + t² ½ W₁² + …` and `U₂ = 1 + t² W₂ + …` (any parametrizations agreeing to
these orders), with the DKH conditions `[W₁, βE] = −O₁` and `[W₂, βE] = −[W₁, E₁]`. Then
`U₂ U₁ H U₁† U₂† = βE + t E₁ + t² ½ [W₁, O₁] + O(t³)`, all three terms are even
(block-diagonal), and their sum is `H_DKH2`. -/
theorem dkh2_decoupling (β E E₁ O₁ W₁ W₂ : A) (U₁ U₂ : PowerSeries A)
    (hE : IsBetaEven β E) (hE₁ : IsBetaEven β E₁) (hO₁ : IsBetaOdd β O₁)
    (hW₁odd : IsBetaOdd β W₁) (hW₁ : star W₁ = -W₁) (hW₂ : star W₂ = -W₂)
    (hU₁0 : PowerSeries.coeff 0 U₁ = 1) (hU₁1 : PowerSeries.coeff 1 U₁ = W₁)
    (hU₁2 : PowerSeries.coeff 2 U₁ = (1 / 2 : ℝ) • (W₁ * W₁))
    (hU₂0 : PowerSeries.coeff 0 U₂ = 1) (hU₂1 : PowerSeries.coeff 1 U₂ = 0)
    (hU₂2 : PowerSeries.coeff 2 U₂ = W₂)
    (hCond₁ : W₁ * (β * E) - (β * E) * W₁ = -O₁)
    (hCond₂ : W₂ * (β * E) - (β * E) * W₂ = -(W₁ * E₁ - E₁ * W₁)) :
    PowerSeries.coeff 0
          (U₂ * (U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁) * psAdjoint U₂) = β * E ∧
      PowerSeries.coeff 1
          (U₂ * (U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁) * psAdjoint U₂) = E₁ ∧
      PowerSeries.coeff 2
          (U₂ * (U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁) * psAdjoint U₂) =
        (1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁) ∧
      IsBetaEven β (β * E) ∧ IsBetaEven β E₁ ∧
      IsBetaEven β ((1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁)) ∧
      β * E + E₁ + (1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁) = dkh2Hamiltonian β E E₁ O₁ W₁ := by
  set H₁ := U₁ * dkhStartHamiltonian β E E₁ O₁ * psAdjoint U₁ with hH₁
  obtain ⟨k0, k1⟩ := dkh_coeff_one β E E₁ O₁ W₁ U₁ hU₁0 hU₁1 hW₁
  have k2 := dkh_coeff_two β E E₁ O₁ W₁ U₁ hU₁0 hU₁1 hU₁2 hW₁ hCond₁
  rw [← hH₁] at k0 k1 k2
  have hO : O₁ + (W₁ * (β * E) - β * E * W₁) = 0 := by rw [hCond₁]; abel
  rw [hO, add_zero] at k1
  have hpar := dkh_coeff_two_parity hE₁ hO₁ hW₁odd
  refine ⟨?_, ?_, ?_, ?_, hE₁, hpar.2, rfl⟩
  · simp only [coeff_mul_zero', coeff_psAdjoint, hU₂0, k0, star_one, one_mul, mul_one]
  · simp only [coeff_mul_one', coeff_mul_zero', coeff_psAdjoint, hU₂0, hU₂1, k0, k1, star_one,
      star_zero, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
  · simp only [coeff_mul_two', coeff_mul_one', coeff_mul_zero', coeff_psAdjoint, hU₂0, hU₂1,
      hU₂2, k0, k1, k2, star_one, star_zero, hW₂, one_mul, mul_one, zero_mul, mul_zero, add_zero]
    have h2 : W₁ * E₁ - E₁ * W₁ = -(W₂ * (β * E) - β * E * W₂) := by rw [hCond₂, neg_neg]
    rw [h2]
    noncomm_ring
  · exact (congrArg (β * ·) hE).trans (mul_assoc β E β).symm

end Series

section X2CLink

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- **Link to X2C (RQ-10).** Let `U` be any unitary whose electronic columns span the graph of
`X`: `Uᴴ [1; 0] = [1; X] G` for some `G`. Then the upper (electronic) block of `U D Uᴴ` has the
same spectrum as the X2C Hamiltonian `h₊ = x2cUpper A B C X`. So an exact decoupling (for
instance a converged DKH transformation) that selects the X2C electronic subspace gives the X2C
electronic spectrum. No decoupling equation is needed for this. -/
theorem dkh_exact_spectrum_eq_x2c (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix m m 𝕜)
    (X : Matrix m n 𝕜) (U : Matrix (n ⊕ m) (n ⊕ m) 𝕜) (hU : U ∈ Matrix.unitaryGroup (n ⊕ m) 𝕜)
    (G : Matrix n n 𝕜) (hCol : Uᴴ * fromRows 1 (0 : Matrix m n 𝕜) = fromRows 1 X * G) :
    spectrum 𝕜 (toBlocks₁₁ (U * fromBlocks A B Bᴴ C * Uᴴ)) = spectrum 𝕜 (x2cUpper A B C X) := by
  set R := x2cRenorm X with hRdef
  set F : Matrix (n ⊕ m) n 𝕜 := fromRows 1 X with hFdef
  set e₁ : Matrix (n ⊕ m) n 𝕜 := fromRows 1 (0 : Matrix m n 𝕜) with he₁
  set D := fromBlocks A B Bᴴ C with hD
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff.mp hU)
  have he₁H : e₁ᴴ = fromCols 1 0 := by
    rw [he₁, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      conjTranspose_zero]
  have hblk : ∀ M : Matrix (n ⊕ m) (n ⊕ m) 𝕜, toBlocks₁₁ M = e₁ᴴ * M * e₁ := by
    intro M
    conv_rhs => rw [← fromBlocks_toBlocks M]
    rw [he₁H, he₁, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  have hFF : Fᴴ * F = 1 + Xᴴ * X := by
    rw [hFdef, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_one, Matrix.one_mul]
  have hFDF : Fᴴ * D * F = A + B * X + Xᴴ * Bᴴ + Xᴴ * C * X := by
    rw [hFdef, hD, conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.mul_assoc,
      fromBlocks_mul_fromRows, fromCols_mul_fromRows, conjTranspose_one]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc]
    abel
  -- `R` is invertible with `R (1 + XᴴX) R = 1`
  have hRinv : R⁻¹ = R * (1 + Xᴴ * X) := x2cRenorm_inv X
  have hRdet : IsUnit R.det := by
    apply Matrix.isUnit_det_of_right_inverse (B := R * (1 + Xᴴ * X))
    rw [← Matrix.mul_assoc]; exact x2cRenorm_mul_self_mul X
  have hRmid : R * (1 + Xᴴ * X) * R = 1 := by
    rw [← hRinv]; exact Matrix.nonsing_inv_mul R hRdet
  have hRH : Rᴴ = R := x2cRenorm_isHermitian X
  set K := R⁻¹ * G with hK
  have hG : G = R * K := by rw [hK, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet,
    Matrix.one_mul]
  -- the electronic columns `V₁ = Uᴴ e₁ = F G` are orthonormal
  have hV : (F * G)ᴴ * (F * G) = 1 := by
    rw [← hCol, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hUU, Matrix.one_mul, he₁H, he₁, fromCols_mul_fromRows]
    simp
  have hKK : Kᴴ * K = 1 := by
    have h := hV
    rw [hG, conjTranspose_mul, conjTranspose_mul, hRH] at h
    rw [← h]
    calc Kᴴ * K = Kᴴ * (R * (1 + Xᴴ * X) * R) * K := by rw [hRmid, Matrix.mul_one]
      _ = Kᴴ * R * Fᴴ * (F * (R * K)) := by
        rw [← hFF]; simp only [Matrix.mul_assoc]
  have hKu : K ∈ unitary (Matrix n n 𝕜) := by
    rw [← Matrix.unitaryGroup, mem_unitaryGroup_iff']; exact hKK
  have hconj : toBlocks₁₁ (U * D * Uᴴ) = star K * x2cUpper A B C X * K := by
    rw [hblk, show e₁ᴴ * (U * D * Uᴴ) * e₁ = (Uᴴ * e₁)ᴴ * D * (Uᴴ * e₁) by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc],
      hCol, hG, x2cUpper, ← hRdef, ← hFDF, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, hRH]
    simp only [Matrix.mul_assoc]
  rw [hconj]
  exact Unitary.spectrum_star_left_conjugate (U := ⟨K, hKu⟩)

end X2CLink

end Coelestis.Relativistic
