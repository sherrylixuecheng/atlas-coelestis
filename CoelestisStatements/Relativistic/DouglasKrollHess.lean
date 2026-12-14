import CoelestisStatements.Relativistic.FoldyWouthuysen
import CoelestisStatements.Relativistic.X2CDecoupling
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# RQ-09 · Douglas–Kroll–Hess decoupling, second order (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Relativistic/DouglasKrollHess.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.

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
  sorry

variable [Algebra ℝ A]

/-- The even part `½ (x + β x β)`. -/
noncomputable def betaEvenPart (β x : A) : A := (1 / 2 : ℝ) • (x + β * x * β)

/-- The odd part `½ (x − β x β)`. -/
noncomputable def betaOddPart (β x : A) : A := (1 / 2 : ℝ) • (x - β * x * β)

/-- **Even/odd splitting.** `x = even(x) + odd(x)`. -/
theorem betaEvenPart_add_betaOddPart (β x : A) : betaEvenPart β x + betaOddPart β x = x := by
  sorry

/-- The even part is even when `β² = 1`. -/
theorem isBetaEven_betaEvenPart {β : A} (hβ : β * β = 1) (x : A) :
    IsBetaEven β (betaEvenPart β x) := by
  sorry

/-- The odd part is odd when `β² = 1`. -/
theorem isBetaOdd_betaOddPart {β : A} (hβ : β * β = 1) (x : A) :
    IsBetaOdd β (betaOddPart β x) := by
  sorry

/-- Parities of the second-order terms: `[W₁, E₁]` is odd and `½ [W₁, O₁]` is even. -/
theorem dkh_coeff_two_parity {β E₁ O₁ W₁ : A} (hE₁ : IsBetaEven β E₁) (hO₁ : IsBetaOdd β O₁)
    (hW₁ : IsBetaOdd β W₁) :
    IsBetaOdd β (W₁ * E₁ - E₁ * W₁) ∧ IsBetaEven β ((1 / 2 : ℝ) • (W₁ * O₁ - O₁ * W₁)) := by
  sorry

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
  sorry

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
  sorry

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

/-- **Unitarity fixes the second coefficient.** For `U = Σ a_k (tW)^k` with `a₀ = a₁ = 1`,
anti-Hermitian `W` and `W² ≠ 0`, the `t²` part of `U U†` vanishes iff `a₂ = ½`
(the `t⁰` and `t¹` parts are `1` and `0` for every such `a`). -/
theorem dkhParam_unitary_coeff_two_iff (a : ℕ → ℝ) (W : A) (ha0 : a 0 = 1) (ha1 : a 1 = 1)
    (hW : star W = -W) (hW2 : W * W ≠ 0) :
    PowerSeries.coeff 0 (dkhParam a W * psAdjoint (dkhParam a W)) = 1 ∧
      PowerSeries.coeff 1 (dkhParam a W * psAdjoint (dkhParam a W)) = 0 ∧
      (PowerSeries.coeff 2 (dkhParam a W * psAdjoint (dkhParam a W)) = 0 ↔ a 2 = 1 / 2) := by
  sorry

omit [StarRing A] [StarModule ℝ A] in
/-- **Exponential parametrization**: coefficients `1, W, ½ W²`. -/
theorem dkhExp_coeff (W : A) :
    PowerSeries.coeff 0 (dkhExp W) = 1 ∧ PowerSeries.coeff 1 (dkhExp W) = W ∧
      PowerSeries.coeff 2 (dkhExp W) = (1 / 2 : ℝ) • (W * W) := by
  sorry

/-- **Exponential parametrization is unitary**: `exp(tW) exp(tW)† = 1` for anti-Hermitian `W`. -/
theorem dkhExp_mul_psAdjoint (W : A) (hW : star W = -W) :
    dkhExp W * psAdjoint (dkhExp W) = 1 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end X2CLink

end Coelestis.Relativistic
