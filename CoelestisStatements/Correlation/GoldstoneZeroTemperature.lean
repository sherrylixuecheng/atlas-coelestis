import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# CR-07 · Zero-temperature (Goldstone) limit of the finite linked-cluster free energy (statement)

**Theory.** Linked-cluster theorem, zero-temperature form (Goldstone 1957): the ground-state
energy shift `E₀(λ) − E₀(0)` of `H(λ) = H₀ + λV` is the `β → ∞` limit of the connected thermal
free energy `−β⁻¹ log (Tr e^{−βH(λ)} / Tr e^{−βH₀})`, whose Taylor coefficients in `λ` are
the connected Wick-diagram sums (CR-07.1/.2, LeanCondensedMatter).

**Setting.** A finite configuration space `Config` (for the fermionic statements, the
occupation configurations of finitely many modes). `H₀` is diagonal with real energies
`energy`, `V` is an algebraic Fock operator, `λ` is real for the value-level limit.

**Assumptions (explicit hypotheses).**
* `hHerm`: `V` is Hermitian, `⟨m|V|n⟩ = conj ⟨n|V|m⟩`.
* `hE`, `hE₀`: `E` and `E₀` are the ground-state energies of `H(λ)` and `H(0)`
  (`IsGroundEnergy`: an eigenvalue lying below the real part of every eigenvalue).
* CR-07.6 additionally assumes, as explicit hypotheses, a `β`-uniform region `U ∋ 0` on which
  the normalized partition function avoids the branch cut (`hslit`) and on which the rescaled
  logarithm converges locally uniformly (`hconv`). This is the remaining analytic input
  (see "Not covered").

**Results.**
* CR-07.4 `goldstone_zeroTemperature_limit`: for Hermitian `V` and real `λ`,
  `−β⁻¹ · log(Z(λ,β)/Z(0,β)) → E − E₀` as `β → ∞`. No spectral gap is needed at this level.
* CR-07.5 `goldstone_limit_eq_groundShift`: any locally uniform `β → ∞` limit `G` of the
  rescaled connected free energy equals the ground-state shift at real points of its domain.
* CR-07.6 `goldstone_tendsto_connected_coeff`: under `hslit` and `hconv`, the rescaled connected
  fermionic Wick-diagram sums `−β⁻¹ Σ_{connected} A_β(d)` at order `n ≥ 1` converge to the
  `n`-th derivative of `G` at `0`, i.e. `n!` times the `n`-th Taylor coefficient of the ground
  state shift.

**Proof sketch.** The Hamiltonian matrix is Hermitian; in its orthonormal eigenbasis
`exp(−βH)` acts diagonally, so `Tr e^{−βH} = Σ_i e^{−β e_i}`, and the ground energy is
`min_i e_i`. Then `e^{−βE} ≤ Tr e^{−βH} ≤ N e^{−βE}` squeezes `−β⁻¹ log Tr e^{−βH}` to `E`.
For CR-07.6, Weierstrass' theorem (`TendstoLocallyUniformlyOn.deriv`) passes locally uniform
convergence to all derivatives, and CR-07.2 identifies the derivatives at `0` with connected
diagram sums.

**Not covered.** The proof that a nondegenerate ground state of `H₀` (a spectral gap) yields a
`β`-independent complex neighbourhood `U` with `hslit` and `hconv` (analytic perturbation of a
simple eigenvalue, Kato–Rellich). The thermodynamic limit. The radius of convergence of the
connected series (handled elsewhere).
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open Filter Topology
open scoped BigOperators

noncomputable section

/-- `E` is the ground-state energy of the finite operator `H`: it is an eigenvalue of `H` and
lies below the real part of every eigenvalue of `H`. -/
def IsGroundEnergy {Config : Type*} [Fintype Config] (H : FiniteContinuousOperator Config)
    (E : ℝ) : Prop :=
  Module.End.HasEigenvalue (H : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)
      (E : ℂ) ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (H : FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config) μ → E ≤ μ.re

section General

variable {Config : Type*} [Fintype Config]

/-- Matrix elements of `H₀ + λV` in the configuration basis. -/
theorem continuousInteractingHamiltonian_basis_apply [DecidableEq Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) (m n : Config) :
    continuousInteractingHamiltonian energy V lam (finiteAnalyticBasis n) m =
      (if m = n then (energy n : ℂ) else 0) + lam * matrixCoeff V m n := by
  sorry

/-- For Hermitian `V` and real coupling, the matrix of `H₀ + λV` is Hermitian. -/
theorem isHermitian_toMatrix_continuousInteractingHamiltonian [DecidableEq Config]
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m)) (lam : ℝ) :
    (LinearMap.toMatrix' (continuousInteractingHamiltonian energy V lam :
      FiniteAnalyticFock Config →ₗ[ℂ] FiniteAnalyticFock Config)).IsHermitian := by
  sorry



end General

section Statements

variable {Config : Type*} [Fintype Config]

/-- Existence of the ground-state energy of `H₀ + λV` for Hermitian `V` and real `λ`. -/
theorem exists_isGroundEnergy [Nonempty Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m)) (lam : ℝ) :
    ∃ E : ℝ, IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E := by
  sorry

/-- **CR-07.4 · Zero-temperature limit of the normalized log partition function.** For a
Hermitian interaction and real coupling `λ`, `−β⁻¹ log(Z(λ,β)/Z(0,β))` tends, as `β → ∞`,
to the ground-state energy shift `E₀(λ) − E₀(0)` of `H₀ + λV`. The function on the left is the
upstream analytic normalized log partition function, whose `λ`-derivatives at `0` are the
connected-diagram sums (CR-07.2). -/
theorem goldstone_zeroTemperature_limit [Nonempty Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m)) (lam : ℝ)
    {E E₀ : ℝ}
    (hE : IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E)
    (hE₀ : IsGroundEnergy (continuousInteractingHamiltonian energy V 0) E₀) :
    Tendsto (fun β : ℝ => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V lam)
      atTop (𝓝 ((E - E₀ : ℝ) : ℂ)) := by
  sorry

/-- **CR-07.5 · A zero-temperature limit of the connected free energy is the ground-state
shift.** If `−β⁻¹ log(Z(λ,β)/Z(0,β))` converges locally uniformly on a set `U` to `G` as
`β → ∞`, then `G(λ) = E₀(λ) − E₀(0)` at every real `λ ∈ U`, for Hermitian `V`. -/
theorem goldstone_limit_eq_groundShift [Nonempty Config] (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m))
    {U : Set ℂ} {G : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn
      (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V z)
      G atTop U)
    (lam : ℝ) (hlam : (lam : ℂ) ∈ U) {E E₀ : ℝ}
    (hE : IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E)
    (hE₀ : IsGroundEnergy (continuousInteractingHamiltonian energy V 0) E₀) :
    G lam = ((E - E₀ : ℝ) : ℂ) := by
  sorry

end Statements

section Coefficients

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- **CR-07.6 · Zero-temperature limit of the connected fermionic diagram sums.** Suppose that
on an open set `U ∋ 0`, for all large `β`, the normalized fermionic partition function avoids
the branch cut of the logarithm (`hslit`), and `−β⁻¹ log(Z(λ,β)/Z(0,β))` converges locally
uniformly to `G` (`hconv`). Then for every `n ≥ 1` the rescaled connected Wick-diagram sum of
order `n` converges to `G⁽ⁿ⁾(0)`. -/
theorem goldstone_tendsto_connected_coeff {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (g : Label → ℂ) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {G : ℂ → ℂ}
    (hslit : ∀ᶠ β : ℝ in atTop, ∀ z ∈ U,
      normalizedAnalyticDysonPartitionFunction (fermionEnergy ε) β
        (fieldInteractionOn Finset.univ create annihilate legs g) z ∈ Complex.slitPlane)
    (hconv : TendstoLocallyUniformlyOn
      (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction
        (fermionEnergy ε) β (fieldInteractionOn Finset.univ create annihilate legs g) z)
      G atTop U)
    (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun β : ℝ => -(β : ℂ)⁻¹ *
        ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin n)) // d.IsConnected},
          wickDiagramAmplitude legs ε β g d.1)
      atTop (𝓝 (iteratedDeriv n G 0)) := by
  sorry

end Coefficients

end

end Coelestis.Correlation

