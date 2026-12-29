import CoelestisStatements.Correlation.GoldstoneZeroTemperature
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# CR-07 · Goldstone zero-temperature limit under a spectral gap (statement)

**Theory.** Linked-cluster theorem, zero-temperature (Goldstone) form: the ground-state energy
shift `E₀(λ) − E₀(0)` of `H(λ) = H₀ + λV` is analytic near `λ = 0` and its Taylor coefficients
are the `β → ∞` limits of `−β⁻¹` times the connected thermal Wick-diagram sums.

**Setting.** A finite configuration space; `H₀` diagonal with real energies; `V` an algebraic Fock
operator; complex coupling `λ`. Norms on `Config → ℂ` are sup norms.

**Assumptions (explicit hypotheses).**
* `hgap`: `H₀` has a unique ground configuration `c₀` with gap `Δ > 0`:
  `energy c₀ + Δ ≤ energy c` for `c ≠ c₀`.
* `hV`: the row sums `Σₙ |⟨m|V|n⟩|` are at most `v`.
* `hrv`: the radius satisfies `r v ≤ Δ/8`; it does not depend on `β`.
* For the identification with ground energies (real `λ`): `V` Hermitian.

**Results.**
* CR-07.7 `goldstone_gap_branch_tendsto`: on `|λ| < r` there is a holomorphic `G`, `G 0 = 0`,
  and for large `β` a holomorphic branch `L β` of `log(Z(λ,β)/Z(0,β))` agreeing with the principal
  logarithm near `0`, with `−β⁻¹ L β → G` uniformly; `G λ = E₀(λ) − E₀(0)` at real `λ`
  (Hermitian `V`).
* CR-07.8 `goldstone_gap_tendsto_connected_coeff`: for fermions, the rescaled connected
  Wick-diagram sums of order `n ≥ 1` converge to `G⁽ⁿ⁾(0)`.
* CR-07.9 `goldstone_slit_conv_iteratedDeriv_eq_zero`: the principal-branch hypotheses of CR-07.6
  (`hslit`, `hconv`) force `G⁽ⁿ⁾(0) = 0` for `n ≥ 1`. They fail as soon as the shift is
  non-constant, because `Z(λ,β)/Z(0,β) ≈ e^{−β(E₀(λ)−E₀(0))}` winds around `0` when
  `Im E₀(λ) ≠ 0`. So CR-07.6's hypotheses cannot be derived from a gap; CR-07.7/.8 replace them.

**Proof sketch.** A contraction (fixed point of `x ↦ λ(V(e₀+x))ᵢ/(E(x) − eᵢ)`, Lipschitz
constant `1/2` for `|λ|v ≤ Δ/8`) gives the perturbed ground eigenvector `ψ = e₀ + x` and eigenvalue
`E(λ)`, holomorphic as a uniform limit of holomorphic iterates. The similarity `S = 1 + x e₀ᵀ`
makes `e₀` an eigenvector of `T = S⁻¹HS`; `Tr e^{−βT} − e^{−βE}` is a sum of diagonal entries of
`e^{−βW}` for a matrix `W` equal to `T` off row `c₀`, and `‖e^{−βW}‖ ≤ e^{−β(e₀+Δ−2|λ|v)}` from a
row-sum bound on `c − W`. Hence `Z e^{βE} = 1 + u` with `|u| ≤ N e^{−5βΔ/8}`, and
`L β = −β(E − e₀) + log(1+u) − log(1+u₀)` is the required branch. Weierstrass' theorem and
CR-07.2 give the coefficients. CR-07.9 uses `|Im log| ≤ π` and the open mapping theorem.

**Not covered.** Goldstone's time-ordered ground-state diagram rules; the thermodynamic limit; an
optimal radius (`r v ≤ Δ/8` is not sharp); the radius of convergence of the connected series.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open Filter Topology
open scoped BigOperators

noncomputable section

section Assembly

variable {Config : Type*} [Fintype Config] [DecidableEq Config]

/-- **CR-07.7 · Goldstone limit on a `β`-independent disk under a spectral gap.**
Let `H₀` have a unique ground configuration `c₀` with gap `Δ > 0`, and let the row sums of
`|⟨m|V|n⟩|` be at most `v`. On the disk `|λ| < r` with `r v ≤ Δ/8` (a radius independent of `β`)
there is a holomorphic `G` with `G 0 = 0` and, for all large `β`, a holomorphic branch `L β` of
`log(Z(λ,β)/Z(0,β))` on the disk that agrees with the principal logarithm near `0`, such that
`−β⁻¹ L β → G` uniformly on the disk. For Hermitian `V` and real `λ` in the disk, `G λ` is the
ground-state shift `E₀(λ) − E₀(0)`. -/
theorem goldstone_gap_branch_tendsto (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {c₀ : Config} {Δ v r : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ c, c ≠ c₀ → energy c₀ + Δ ≤ energy c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff V m n‖ ≤ v) (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      (∀ _hHerm : ∀ m n : Config, matrixCoeff V m n = star (matrixCoeff V n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian energy V lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian energy V 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ)) ∧
      ∃ L : ℝ → ℂ → ℂ,
        (∀ᶠ β : ℝ in atTop, DifferentiableOn ℂ (L β) (Metric.ball 0 r) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) r,
            Complex.exp (L β z) = normalizedAnalyticDysonPartitionFunction energy β V z) ∧
          L β =ᶠ[𝓝 0] analyticNormalizedLogPartitionFunction energy β V) ∧
        TendstoUniformlyOn (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * L β z) G atTop
          (Metric.ball 0 r) := by
  sorry

end Assembly

section Coefficients

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- **CR-07.8 · Goldstone coefficient form under a spectral gap (fermions).** If the free
fermionic Hamiltonian has a unique ground configuration with gap `Δ > 0` and the interaction's
row sums are at most `v`, then on the `β`-independent disk `|λ| < r` (`r v ≤ Δ/8`) there is a
holomorphic `G` with `G 0 = 0`, equal to the ground-state shift `E₀(λ) − E₀(0)` at real `λ` for
Hermitian interactions, such that for every `n ≥ 1` the rescaled connected Wick-diagram sum of
order `n` converges to `G⁽ⁿ⁾(0)` as `β → ∞`. -/
theorem goldstone_gap_tendsto_connected_coeff {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (g : Label → ℂ) {c₀ : Occupation Mode} {Δ v r : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff (fieldInteractionOn Finset.univ create annihilate legs g) m n‖
      ≤ v)
    (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      (∀ _hHerm : ∀ m n, matrixCoeff (fieldInteractionOn Finset.univ create annihilate legs g) m n
          = star (matrixCoeff (fieldInteractionOn Finset.univ create annihilate legs g) n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε)
            (fieldInteractionOn Finset.univ create annihilate legs g) lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε)
            (fieldInteractionOn Finset.univ create annihilate legs g) 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ)) ∧
      ∀ n : ℕ, n ≠ 0 → Tendsto (fun β : ℝ => -(β : ℂ)⁻¹ *
          ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
            (Finset.univ : Finset (Fin n)) // d.IsConnected},
            wickDiagramAmplitude legs ε β g d.1)
        atTop (𝓝 (iteratedDeriv n G 0)) := by
  sorry

end Coefficients

section Degeneracy

variable {Config : Type*} [Fintype Config] [DecidableEq Config]

/-- **CR-07.9 · The principal-branch hypotheses of CR-07.6 force a trivial limit.** If on an open
set `U ∋ 0` the normalized partition function avoids the branch cut for all large `β` and the
principal `−β⁻¹ log(Z(λ,β)/Z(0,β))` converges locally uniformly to `G`, then `G` is real-valued
on `U`, hence locally constant at `0`, so every derivative `G⁽ⁿ⁾(0)`, `n ≥ 1`, vanishes. Thus
the hypotheses of CR-07.6 cannot hold whenever the ground-state shift is non-constant near `0`;
CR-07.7/CR-07.8 use the continuous branch instead. -/
theorem goldstone_slit_conv_iteratedDeriv_eq_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) {U : Set ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) {G : ℂ → ℂ}
    (hslit : ∀ᶠ β : ℝ in atTop, ∀ z ∈ U,
      normalizedAnalyticDysonPartitionFunction energy β V z ∈ Complex.slitPlane)
    (hconv : TendstoLocallyUniformlyOn
      (fun (β : ℝ) (z : ℂ) => -(β : ℂ)⁻¹ * analyticNormalizedLogPartitionFunction energy β V z)
      G atTop U)
    (n : ℕ) (hn : n ≠ 0) : iteratedDeriv n G 0 = 0 := by
  sorry

end Degeneracy

end

end Coelestis.Correlation
