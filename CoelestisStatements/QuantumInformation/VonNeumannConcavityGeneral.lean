import ToMathlib.Analysis.InnerProductSpace.VonNeumannEntropy
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

/-!
# QI-01 · Concavity of the von Neumann entropy without a rank assumption

**Theory.** The von Neumann entropy is concave: for density operators `ρᵢ` and probabilities
`pᵢ`, `Σᵢ pᵢ S(ρᵢ) ≤ S(Σᵢ pᵢ ρᵢ)` (Nielsen–Chuang Theorem 11.8). The imported QI-01.5 assumes that
the mixture has strictly positive eigenvalues (full rank); this module removes that assumption.

**Setting.** AxQMLib's operator-level entropy `ContinuousLinearMap.vonNeumannEntropy` (Shannon
entropy of the eigenvalues) and relative entropy `quantumRelativeEntropy ρ σ =
re tr(ρ log ρ) − re tr(ρ log σ)` with the operator logarithm from the continuous functional
calculus, on a finite-dimensional complex inner-product space `E`.

**Assumptions.** Each `ρᵢ` is a density operator, the weights are nonnegative and sum to `1`,
and `σ = Σᵢ pᵢ ρᵢ` is a density operator (the last follows from the others; it is kept as a
hypothesis in the same form as QI-01.5). No eigenvalue of `σ` or `ρᵢ` needs to be positive.

**Proof sketch.** `log 1 = 0`, so `D(τ ‖ 1) = re tr(τ log τ) = −S(τ)` for every density operator.
The identity has full support, so the support-condition form of Lindblad's joint convexity
(AxQMLib, `quantumRelativeEntropy_jointly_convex_sum_of_hasSupportLE`, used as QI-19's upstream
result) applies with `σₖ = 1`: `D(Σ pᵢ ρᵢ ‖ 1) ≤ Σ pᵢ D(ρᵢ ‖ 1)`, i.e. `−S(σ) ≤ −Σ pᵢ S(ρᵢ)`.

**Not covered.** Physlib's matrix-level entropy `Sᵥₙ` (no bridge between the two definitions),
strict concavity and the upper bound `S(σ) ≤ Σ pᵢ S(ρᵢ) + H(p)`.

Catalogue id QI-01 (extension; proposed proposition ID in the report). Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open ContinuousLinearMap

/-- **Concavity of the von Neumann entropy** for arbitrary finite mixtures of density operators,
with no rank or positivity assumption on the eigenvalues. -/
theorem vonNeumannEntropy_concave_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] {ρ : ι → E →L[ℂ] E} (hρ : ∀ i, (ρ i).IsDensityOp)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {σ : E →L[ℂ] E} (hσ : σ.IsDensityOp) (hσ_eq : σ = ∑ i, (p i : ℂ) • ρ i) :
    ∑ i, p i * (ρ i).vonNeumannEntropy ≤ σ.vonNeumannEntropy := by
  sorry

end Coelestis.QuantumInformation
