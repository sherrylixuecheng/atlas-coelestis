import CoelestisStatements.Correlation.GoldstoneSpectralGap
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# CR-07 · Convergence of the finite fermionic Goldstone series

For a finite fermionic occupation space, assume a unique free ground configuration with
gap Δ and an interaction whose matrix row sums are bounded by v. On any disk of positive
radius r with r v ≤ Δ / 8, the rescaled connected thermal Wick series converges for all
sufficiently large inverse temperatures. Its sum tends uniformly on that disk to the sum
of the series of coefficientwise limits. For a Hermitian interaction and real coupling,
the limiting sum is the actual shift of the ground energy.

The proof uses the spectral-gap logarithm, Weierstrass convergence of the derivatives,
the thermal linked-cluster identity and Taylor's theorem on a complex disk. It identifies
the zero-temperature coefficients by thermal limits.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open Filter Topology
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The connected thermal series and its coefficientwise zero-temperature limit
both sum on a common disk, and the thermal sums converge uniformly to the limiting sum. -/
theorem goldstone_gap_connected_series {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (g : Label → ℂ) {c₀ : Occupation Mode} {Δ v r : ℝ}
    (hΔ : 0 < Δ)
    (hgap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff
      (fieldInteractionOn Finset.univ create annihilate legs g) m n‖ ≤ v)
    (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    let V := fieldInteractionOn Finset.univ create annihilate legs g
    let A := fun (β : ℝ) (n : ℕ) =>
      (-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹ *
        ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
          wickDiagramAmplitude legs ε β g d.1
    ∃ (a : ℕ → ℂ) (G : ℂ → ℂ) (L : ℝ → ℂ → ℂ),
      (∀ n, Tendsto (fun β : ℝ => A β n) atTop (𝓝 (a n))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => a n * z ^ (n + 1)) (G z)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) r,
        Complex.exp (L β z) = normalizedAnalyticDysonPartitionFunction
          (fermionEnergy ε) β V z ∧
        HasSum (fun n => A β n * z ^ (n + 1)) (-(β : ℂ)⁻¹ * L β z)) ∧
      TendstoUniformlyOn (fun β z => ∑' n, A β n * z ^ (n + 1))
        G atTop (Metric.ball 0 r) ∧
      ∀ _hHerm : ∀ m n, matrixCoeff V m n = star (matrixCoeff V n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ) := by
  sorry

end

end Coelestis.Correlation
