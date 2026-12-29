import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# QA-35 · Complex one-channel GKLS support leakage

For a Hermitian projection Q and a density matrix written RR† with support
orthogonal to Q, the Hamiltonian commutator and the anticommutator loss terms
have zero Q-weighted trace. The gain term equals tr((QLR)(QLR)†). Its real part
is nonnegative, which gives the complex instantaneous leakage statement for
one channel rather than restricting to real transposes.

QA-32 extension (appended): for finitely many channels `(γⱼ, Lⱼ)` with real rates,
`tr(Q 𝓛(RR†)) = Σⱼ γⱼ tr((Q Lⱼ R)(Q Lⱼ R)†)` (sum of the one-channel identity); with nonnegative
rates it is nonnegative, and, given `R Rinv = P` and `P R = R`, it vanishes iff `Q Lⱼ P = 0` for
every channel with `γⱼ > 0`.

Finite time (appended, sufficiency half of Baumgartner–Narnhofer 2008, Lemma 11): with a
Hermitian projector `P`, Hermitian `K` and real rates, if `(1 − P) Lⱼ P = 0` for every channel and
`(1 − P) K_eff P = 0` with `K_eff = K − (i/2) Σⱼ γⱼ Lⱼ†Lⱼ`, then `𝓛` preserves operators supported
in `P`, and so does `exp(t 𝓛)` (matrix exponential of the vectorized generator) for every real `t`.
The jump condition with `(1 − P) K P = 0` alone is not enough (counterexample in the tests).
The generator is traceless, so `exp(t 𝓛)` preserves the trace; for Hermitian `K` and real rates
it also commutes with `†` (Hermiticity preservation).
Not covered: the converse (necessity) of the support criterion and (complete) positivity of
`exp(t 𝓛)`.
-/

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

/-- Single-channel dissipator plus a coherent commutator. -/
noncomputable def gklsSingleChannel {n : Type*} [Fintype n]
    (K L ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (K * ρ - ρ * K) +
    (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)))

/-- Complex trace identity for instantaneous leakage through a Hermitian support projector. -/
theorem complex_gkls_single_leakage {n : Type*} [Fintype n]
    (Q K L R : Matrix n n ℂ) (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsSingleChannel K L (R * Rᴴ)) =
      trace ((Q * L * R) * (Q * L * R)ᴴ) ∧
      0 ≤ (trace (Q * gklsSingleChannel K L (R * Rᴴ))).re := by
  sorry

-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QA-32: multichannel sum of QA-35.1

/-- Complex GKLS generator with a coherent commutator and finitely many jump channels
`(γ j, L j)`, `γ j` real rates. -/
noncomputable def gklsMultiChannel {n ι : Type*} [Fintype n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (-Complex.I) • (K * ρ - ρ * K) +
    ∑ j, (γ j : ℂ) • (L j * ρ * (L j)ᴴ -
      (1 / 2 : ℂ) • ((L j)ᴴ * L j * ρ + ρ * ((L j)ᴴ * L j)))

/-- Multichannel complex GKLS leakage sum rule: tr(Q 𝓛(RR†)) = Σⱼ γⱼ tr((Q Lⱼ R)(Q Lⱼ R)†). -/
theorem complex_gkls_multi_leakage {n ι : Type*} [Fintype n] [Fintype ι]
    (Q K R : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsMultiChannel K γ L (R * Rᴴ)) =
      ∑ j, (γ j : ℂ) * trace ((Q * L j * R) * (Q * L j * R)ᴴ) := by
  sorry

/-- With nonnegative rates the multichannel leakage is a nonnegative real number. -/
theorem complex_gkls_multi_leakage_nonneg {n ι : Type*} [Fintype n] [Fintype ι]
    (Q K R : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) (hRates : ∀ j, 0 ≤ γ j) :
    0 ≤ trace (Q * gklsMultiChannel K γ L (R * Rᴴ)) := by
  sorry

/-- Zero-leakage equivalence: with nonnegative rates, `R Rinv = P` and `P R = R`, the
instantaneous leakage vanishes iff `Q Lⱼ P = 0` for every channel with positive rate. -/
theorem complex_gkls_multi_leakage_zero_iff {n ι : Type*} [Fintype n] [Fintype ι]
    (P Q K R Rinv : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) (hRates : ∀ j, 0 ≤ γ j)
    (hRinv : R * Rinv = P) (hPR : P * R = R) :
    trace (Q * gklsMultiChannel K γ L (R * Rᴴ)) = 0 ↔
      ∀ j, 0 < γ j → Q * L j * P = 0 := by
  sorry


-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QA-32: finite-time support invariance

/-- Effective non-Hermitian Hamiltonian `K_eff = K − (i/2) Σⱼ γⱼ Lⱼ† Lⱼ` of the GKLS generator. -/
noncomputable def gklsEffHam {n ι : Type*} [Fintype n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  K - (Complex.I / 2) • ∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)

/-- Matrix of the GKLS superoperator on the vectorized index `n × n`: the column at `(k, l)` is
the image `𝓛(E_{kl})` of the matrix unit, read entrywise. -/
noncomputable def gklsSuperMatrix {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q => gklsMultiChannel K γ L (Matrix.single q.1 q.2 1) p.1 p.2

/-- GKLS evolution `ρ(t) = exp(t 𝓛) ρ`, with `exp` the matrix exponential of the
vectorized generator. -/
noncomputable def gklsEvolution {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j =>
    (NormedSpace.exp ((t : ℂ) • gklsSuperMatrix K γ L) *ᵥ fun q => ρ q.1 q.2) (i, j)

/-- **Generator-level support invariance** (sufficiency half of Baumgartner–Narnhofer 2008,
Lemma 11). For a Hermitian projector `P`, a Hermitian Hamiltonian `K` and real rates: if
`(1 − P) Lⱼ P = 0` for every channel and `(1 − P) K_eff P = 0`, then `𝓛` maps operators supported
in `P` (`(1 − P) X = 0 = X (1 − P)`) to operators supported in `P`. -/
theorem gkls_generator_preserves_support {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P K X : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hIdem : P * P = P) (hHermP : Pᴴ = P) (hHermK : Kᴴ = K)
    (hJump : ∀ j, (1 - P) * L j * P = 0) (hEff : (1 - P) * gklsEffHam K γ L * P = 0)
    (hLeft : (1 - P) * X = 0) (hRight : X * (1 - P) = 0) :
    (1 - P) * gklsMultiChannel K γ L X = 0 ∧ gklsMultiChannel K γ L X * (1 - P) = 0 := by
  sorry

/-- **Finite-time support invariance** (sufficiency half of Baumgartner–Narnhofer 2008,
Lemma 11: `P` is a collecting subspace). Under the hypotheses of
`gkls_generator_preserves_support`, if `ρ` is supported in `P` then so is `exp(t 𝓛) ρ` for every
real `t`, in particular for all `t ≥ 0`. -/
theorem gkls_evolution_preserves_support {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P K ρ : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hIdem : P * P = P) (hHermP : Pᴴ = P) (hHermK : Kᴴ = K)
    (hJump : ∀ j, (1 - P) * L j * P = 0) (hEff : (1 - P) * gklsEffHam K γ L * P = 0)
    (hLeft : (1 - P) * ρ = 0) (hRight : ρ * (1 - P) = 0) (t : ℝ) :
    (1 - P) * gklsEvolution K γ L t ρ = 0 ∧ gklsEvolution K γ L t ρ * (1 - P) = 0 := by
  sorry

/-- **Trace annihilation.** The GKLS generator is traceless: `tr 𝓛(X) = 0` for every `X`. -/
theorem gkls_trace_generator {n ι : Type*} [Fintype n] [Fintype ι]
    (K X : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) :
    trace (gklsMultiChannel K γ L X) = 0 := by
  sorry

/-- **Trace preservation.** `tr(exp(t 𝓛) ρ) = tr ρ` for every real `t`. -/
theorem gkls_evolution_trace {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) :
    trace (gklsEvolution K γ L t ρ) = trace ρ := by
  sorry

/-- **Hermiticity preservation.** For a Hermitian Hamiltonian and real rates,
`(exp(t 𝓛) ρ)† = exp(t 𝓛) ρ†` for every real `t`; in particular Hermitian states stay Hermitian. -/
theorem gkls_evolution_conjTranspose {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (hHermK : Kᴴ = K) (t : ℝ)
    (ρ : Matrix n n ℂ) :
    (gklsEvolution K γ L t ρ)ᴴ = gklsEvolution K γ L t ρᴴ := by
  sorry

-- BEGIN QA-32 finite-time invariance (Claude Opus 5.5 medium, 2026-12-25)

/-- **Finite-time support invariance.** Let `P` be a Hermitian projector with complement
`Q = 1 − P`, `K` Hermitian, and suppose no positive-or-negative-rate jump leaves the support
(`Q Lⱼ P = 0` whenever `γⱼ ≠ 0`) and the effective Hamiltonian
`K − (i/2) Σⱼ γⱼ Lⱼ†Lⱼ` does not map the support out of itself (`Q H_eff P = 0`). Then every
solution of `ρ' = 𝓛 ρ` on `t ≥ 0` with `P ρ(0) P = ρ(0)` satisfies `P ρ(t) P = ρ(t)` for all
`t ≥ 0`. -/
theorem complex_gkls_support_invariant {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P Q K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hP : P * P = P) (hPHerm : Pᴴ = P) (hPQ : P + Q = 1) (hK : Kᴴ = K)
    (hJump : ∀ j, γ j ≠ 0 → Q * L j * P = 0)
    (hEff : Q * (K - (Complex.I / 2) • ∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)) * P = 0)
    (ρ : ℝ → Matrix n n ℂ) (hCont : ContinuousOn ρ (Set.Ici 0))
    (hDeriv : ∀ t, 0 ≤ t → HasDerivWithinAt ρ (gklsMultiChannel K γ L (ρ t)) (Set.Ici t) t)
    (hInit : P * ρ 0 * P = ρ 0) :
    ∀ t, 0 ≤ t → P * ρ t * P = ρ t := by
  sorry
-- END QA-32 finite-time invariance

end Coelestis.AdvancedQuantum
