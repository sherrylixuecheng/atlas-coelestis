import CoelestisStatements.Spectroscopy.QuantumDipoleLineShape
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SP-13 · Time-domain KMS condition and the first-order Dyson term (statement)

**Theory.** For a finite-dimensional system the thermal dipole correlation
`C(t) = Tr(ρ μ(t) μ)` (`ρ = e^{-βH}/Z`, `μ(t) = e^{itH} μ e^{-itH}`, ħ = 1) extends to complex
times, the extension is entire, and it satisfies the Kubo–Martin–Schwinger condition
`C(t - iβ) = C(-t)`, the time-domain form of detailed balance (`dipoleLineWeight_kms`/SP-13.18 give the frequency
form). Separately, the weak-drive amplitude used in SP-13.19/SP-13.20 is derived from the Schrödinger
equation: for `U' = -i (H + F e^{-iωt} μ) U`, `U(0) = 1`, the interaction-picture propagator
`U_I(T) = e^{iTH} U(T)` equals `1 + K(T)` up to an explicit remainder of order `|F|²`, where
`K(T) = -iF ∫₀ᵀ e^{-iωs} μ(s) ds` is `firstOrderDysonOperator`.

**Setting and assumptions.** `n` is a finite index type, `H μ : Matrix n n ℂ`, `β : ℝ`. The
complex-time correlation `thermalDipoleCorrelationComplex β H μ z` replaces `t` by `z` in both
exponentials. KMS (SP-13.21/`thermalDipoleCorrelation_kms`) and entireness (`thermalDipoleCorrelationComplex_entire`) need no hypothesis on `H`, `μ` or `β`;
if `Tr e^{-βH} = 0` both sides of the KMS identity vanish. The Bohr-sum form (`thermalDipoleCorrelationComplex_eq_sum`) uses a
unitary diagonalization of `H` and a Hermitian `μ`, as in SP-13.15. For the Dyson estimate
(`interactionPropagator_hasDerivAt`, `dysonRemainder_le`, `dysonRemainder_le_sq`): `H` Hermitian, `μ` arbitrary, `F : ℂ`, `ω : ℝ`, the rotating-wave drive
`H + F e^{-iωt} μ` (`rwaDrivenHamiltonian`), and a solution `U` of the Schrödinger equation on
`[0, T]` with `U(0) = 1` (existence is assumed, not proved). Norms are the operator norm on `ℂⁿ`
with its Euclidean norm (`matrixOpNorm`).

**Which version.** KMS for all complex `z`, plus the real-time corollary. "Extends to an entire
function" is stated as: differentiable on `ℂ`, and every entire function that agrees with `C` on
`ℝ` equals it. Dyson: `‖U_I(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT ≤ (aT)² e^{aT}/2` with
`a = |F| ‖μ‖`, for `T ≥ 0`.

**Not covered.** Existence of the solution `U` (the time-ordered exponential), Dyson terms of
order two and higher, the non-rotating-wave drive `F cos(ωt) μ` (the same proof applies but it is
not stated), infinite-dimensional Hamiltonians, and the KMS condition for general pairs of
observables.

**Proof sketch.** KMS: `e^{aH} e^{bH} = e^{(a+b)H}` (`Matrix.exp_add_of_commute`) turns
`e^{-βH} e^{i(z - iβ)H}` into `e^{izH}`, then cyclicity of the trace and commutation of
`e^{-βH}` with `e^{-izH}`. Entire: `z ↦ e^{czH}` is differentiable (Mathlib's
`differentiable_exp_smul_const`, with a local matrix norm), composed with the trace; uniqueness is
the identity theorem (`AnalyticOnNhd.eq_of_frequently_eq`) at an accumulation point of `ℝ`.
Bohr sum: both sides are entire and agree on `ℝ` by SP-13.15. Dyson: entrywise product rule and
the derivative of the matrix exponential give the interaction-picture equation
`U_I' = A U_I` with `A(t) = -iF e^{-iωt} μ(t)`; `K' = A` by the fundamental theorem of calculus.
Transferred to operators on `ℂⁿ`, where `e^{itH}` is unitary and `‖A(t)‖ ≤ |F| ‖μ‖`, Grönwall gives
`‖U_I(t) - 1‖ ≤ e^{at} - 1`, and the remainder `R = U_I - 1 - K` has `R' = A (U_I - 1)`, so the
fencing theorem (`image_norm_le_of_norm_deriv_right_le_deriv_boundary`) bounds `‖R(T)‖`.

Catalogue id SP-13 (propositions SP-13.21).
-/

set_option autoImplicit false

open Filter Matrix
open scoped Topology

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Thermal dipole correlation at complex time `z`: `Tr(ρ e^{izH} μ e^{-izH} μ)`. On the real axis
it is `thermalDipoleCorrelation` (`thermalDipoleCorrelationComplex_ofReal`). -/
noncomputable def thermalDipoleCorrelationComplex (β : ℝ) (H μ : Matrix n n ℂ) (z : ℂ) : ℂ :=
  trace (gibbsState β H * (NormedSpace.exp ((Complex.I * z) • H) * μ *
    NormedSpace.exp ((-(Complex.I * z)) • H)) * μ)

/-- Rotating-wave driven Hamiltonian `H + F e^{-iωt} μ` (ħ = 1); its interaction-picture
perturbation `F e^{-iωs} μ(s)` is the integrand of `firstOrderDysonOperator`. -/
noncomputable def rwaDrivenHamiltonian (H μ : Matrix n n ℂ) (F : ℂ) (ω t : ℝ) : Matrix n n ℂ :=
  H + (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))) • μ

/-- Second-order Dyson remainder `U_I(T) - 1 - K(T)` of the interaction-picture propagator
`U_I(T) = e^{iTH} U(T)`, with `K` the first-order Dyson operator. -/
noncomputable def dysonRemainder (H μ : Matrix n n ℂ) (F : ℂ) (ω : ℝ) (U : ℝ → Matrix n n ℂ)
    (T : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (T : ℂ)) • H) * U T - 1 - firstOrderDysonOperator H μ F ω T

/-- Operator norm of a matrix acting on `ℂⁿ` with the Euclidean norm (the spectral norm); this
is the norm of Mathlib's scoped `Matrix.Norms.L2Operator` instance (`Matrix.cstar_norm_def`). -/
noncomputable def matrixOpNorm (M : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M‖

/-- **The complex-time correlation extends the real-time one.**
`C(t)` for real `t` is the restriction of `thermalDipoleCorrelationComplex` to the real axis. -/
theorem thermalDipoleCorrelationComplex_ofReal (β : ℝ) (H μ : Matrix n n ℂ) (t : ℝ) :
    thermalDipoleCorrelationComplex β H μ t = thermalDipoleCorrelation β H μ t := by
  sorry

/-- **SP-13.21 · KMS condition in the time domain.** For every complex `z`,
`C(z - iβ) = C(-z)`. No hypothesis on `H`, `μ` or `β` is needed. -/
theorem thermalDipoleCorrelationComplex_kms (β : ℝ) (H μ : Matrix n n ℂ) (z : ℂ) :
    thermalDipoleCorrelationComplex β H μ (z - β * Complex.I) =
      thermalDipoleCorrelationComplex β H μ (-z) := by
  sorry

/-- **KMS condition for the real-time correlation.** `C(t - iβ) = C(-t)` for real
`t`, with `C(-t) = Tr(ρ μ(-t) μ)` the real-time thermal dipole correlation. -/
theorem thermalDipoleCorrelation_kms (β : ℝ) (H μ : Matrix n n ℂ) (t : ℝ) :
    thermalDipoleCorrelationComplex β H μ (t - β * Complex.I) =
      thermalDipoleCorrelation β H μ (-t) := by
  sorry

/-- **The complex-time correlation is entire and is the unique entire extension of
the real-time correlation.** -/
theorem thermalDipoleCorrelationComplex_entire (β : ℝ) (H μ : Matrix n n ℂ) :
    Differentiable ℂ (thermalDipoleCorrelationComplex β H μ) ∧
      ∀ G : ℂ → ℂ, Differentiable ℂ G →
        (∀ t : ℝ, G t = thermalDipoleCorrelation β H μ t) →
        G = thermalDipoleCorrelationComplex β H μ := by
  sorry

/-- **Complex-time Bohr-line formula.** For `H = U diag(E) Uᴴ` with `U` unitary and a
Hermitian dipole, `C(z) = Σ_{a,b} p_a |M_ab|² e^{-iz(E_b - E_a)}` for every complex `z`
(`M = Uᴴ μ U`): the entire extension of SP-13.15 is the same finite sum of exponentials. -/
theorem thermalDipoleCorrelationComplex_eq_sum (β : ℝ) (H μ U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
    (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ) (hμ : μ.IsHermitian) (z : ℂ) :
    thermalDipoleCorrelationComplex β H μ z =
      ∑ a, ∑ b, ((boltzmannWeight β E a * ‖(Uᴴ * μ * U) a b‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(z * ((E b - E a : ℝ) : ℂ) * Complex.I)) := by
  sorry

/-- **Interaction-picture Schrödinger equation.** If `U` solves
`U' = -i (H + F e^{-iωt} μ) U` at `t`, then `U_I(s) = e^{isH} U(s)` satisfies
`U_I'(t) = -i F e^{-iωt} μ(t) U_I(t)` with the Heisenberg dipole `μ(t) = e^{itH} μ e^{-itH}`. -/
theorem interactionPropagator_hasDerivAt (H μ : Matrix n n ℂ) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (t : ℝ)
    (hU : HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * U s)
      (((-Complex.I) * (F * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))))) •
        heisenbergDipole H μ t * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U t)) t := by
  sorry

/-- **First-order Dyson expansion of the interaction-picture propagator, with a
Grönwall remainder bound.** Let `H` be Hermitian and let `U` solve the Schrödinger equation
`U' = -i (H + F e^{-iωt} μ) U` on `[0, T]` with `U(0) = 1`. Then
`‖e^{iTH} U(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT` with `a = |F| ‖μ‖`, where `K` is the first-order
Dyson operator of SP-13.19 and `‖·‖` is the operator norm on `ℂⁿ`. -/
theorem dysonRemainder_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (dysonRemainder H μ F ω U T) ≤
      Real.exp (‖F‖ * matrixOpNorm μ * T) - 1 - ‖F‖ * matrixOpNorm μ * T := by
  sorry

/-- **The Dyson remainder is second order in the drive.** Under the hypotheses of
`dysonRemainder_le`, `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ (|F| ‖μ‖ T)² e^{|F| ‖μ‖ T} / 2`, so
`U_I(T) = 1 + K(T) + O(|F|²)` uniformly for `T` in bounded intervals. -/
theorem dysonRemainder_le_sq (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F : ℂ) (ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt U ((-Complex.I) • (rwaDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (dysonRemainder H μ F ω U T) ≤
      (‖F‖ * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (‖F‖ * matrixOpNorm μ * T) := by
  sorry

end Coelestis.Spectroscopy
