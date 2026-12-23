import Mathlib
import CoelestisStatements.QuantumFoundations.ParticleInBox

/-!
# Particle in a box: completeness of the eigenfunctions in `L²(0, L)` (QM-28 extension)

Theory: the stationary states `ψ_n(x) = √(2/L) sin(nπx/L)`, `n = 1, 2, …`, of a particle in a
box of length `L` (QM-28, `boxState`) form a complete orthonormal family of `L²(0, L)`: every
square-integrable wavefunction `f` is the `L²` limit of its eigenfunction expansion
`∑ₙ cₙ ψ_n` with `cₙ = ∫₀ᴸ f ψ_n`. Equivalently, a square-integrable `f` orthogonal to every
`ψ_n` vanishes almost everywhere, so there is no eigenvector of the box Hamiltonian outside the
closed span of the `ψ_n`.

Setting and assumptions: one dimension; box length `L > 0` is an explicit hypothesis. The
wavefunction is real-valued (the `ψ_n` are real, so a complex wavefunction is handled by its
real and imaginary parts separately) and lies in `L²` of Lebesgue measure on `(0, L]`
(`MemLp f 2 (volume.restrict (Ioc 0 L))`). Convergence is in the `L²(0, L)` norm, stated as
`∫₀ᴸ (f - ∑_{n<N} c_{n+1} ψ_{n+1})² → 0`; no pointwise convergence is claimed.

Version: completeness of the Dirichlet sine family on a finite interval, from Fourier
completeness on the circle.

* `boxState_complete`: the expansion converges to `f` in `L²(0, L)`.
* `boxState_orthogonal_eq_zero`: if `∫₀ᴸ f ψ_n = 0` for every `n ≥ 1`, then `f = 0` a.e. on
  `(0, L]`.

Proof sketch: the vendored PDEAtlas theorem
`PDE.Analysis.Fourier.SineSeries.hasSum_intervalCoefficient_sineL2Mode` reconstructs the odd
extension of `L²(0, 1)` data from its sine coefficients in circle `L²`. The bounded restriction
`circleIntervalRestriction` followed by the real part brings the sum back to `L²(0, 1)`, where
`circleIntervalRestriction_oddIntervalL2` identifies the limit with the data. The `L²` norm
square is the integral of the square (upstream `MeasureTheory.Lp.norm_sq_eq_integral_sq`),
and the rescaling `x = L y` turns the unit-interval sine coefficients `2 ∫₀¹ g sin((n+1)πy)`
into `cₙ₊₁ ψₙ₊₁`.

Not covered: self-adjointness of the Dirichlet Laplacian and the statement that every
`L²` eigenfunction of it is a multiple of some `ψ_n` (only the closed-span statement above),
Parseval's identity `∫ f² = ∑ cₙ²`, pointwise or uniform convergence, complex wavefunctions as
such, higher dimensions.

Catalogue id: QM-32 (derived entry depending on QM-28). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open MeasureTheory Set Filter
open scoped Topology

/-- Expansion coefficient `cₙ = ⟨ψ_n, f⟩ = ∫₀ᴸ f(x) ψ_n(x) dx` of a real wavefunction `f`. -/
noncomputable def boxCoefficient (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, f x * boxState L n x

/-- **Completeness.** For a box of length `L > 0` and a real wavefunction `f ∈ L²(0, L)`, the
eigenfunction expansion `∑_{n ≥ 1} cₙ ψ_n` with `cₙ = ∫₀ᴸ f ψ_n` converges to `f` in
`L²(0, L)`. -/
theorem boxState_complete {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..L,
      (f x - ∑ n ∈ Finset.range N, boxCoefficient L f (n + 1) * boxState L (n + 1) x) ^ 2)
      atTop (𝓝 0) := by
  sorry

/-- **No other directions.** A wavefunction `f ∈ L²(0, L)` orthogonal to every box eigenfunction
`ψ_n`, `n ≥ 1`, vanishes almost everywhere on `(0, L]`. -/
theorem boxState_orthogonal_eq_zero {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (hOrth : ∀ n : ℕ, 1 ≤ n → ∫ x in (0 : ℝ)..L, f x * boxState L n x = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
  sorry

end Coelestis.QuantumFoundations
