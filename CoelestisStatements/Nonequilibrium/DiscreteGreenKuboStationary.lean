import CoelestisStatements.Nonequilibrium.DiscreteGreenKuboLimit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Dist

/-!
# Discrete Einstein–Green–Kubo limit from stationary velocities (NE-31)

Theory: sample velocities `v₀, v₁, …` of a tagged particle with time step `dt`, so that the
displacement after `n` steps is `x_n − x_0 = dt Σ_{i<n} v_i`. If the velocity process is
wide-sense stationary, `E⟨v_i, v_{i+k}⟩ = C_k` for all `i, k`, then the mean-square displacement
is the triangular lag sum `MSD_n = dt² (n C₀ + 2 Σ_{k=1}^{n−1} (n − k) C_k)`, and for an absolutely
summable VACF `MSD_n/(6 dt n)` tends to the discrete Green–Kubo sum (NE-31.1).

Setting and assumptions: a measure space `(Ω, P)`, velocities `v i : Ω → E` in a real inner-product
space with finite second moments (`hL2`), wide-sense stationarity (`hStat`), positive time step
(`hdt`) and absolute summability of the VACF (`hSummable`). The factor `6 = 2d` is the
three-dimensional Einstein normalization inherited from NE-31.1; the identities hold for any `E`.
Version: discrete time, ensemble averages.
Proof sketch: `‖Σ v_i‖² = Σ_{i,j} ⟨v_i, v_j⟩`; integrate term by term (each `⟨v_i, v_j⟩` is
integrable by Cauchy–Schwarz in `L²`); stationarity and symmetry give `C_{|i−j|}`; the double sum
over `|i − j|` is the triangular sum by induction on `n`; then apply NE-31.1.
Not covered: continuous-time sampling, statistical convergence of trajectory estimators,
non-summable correlations (counterexample in NE-31: `C_k = 1`).
Catalogue id: NE-31 (proposed NE-31.2–NE-31.4). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset MeasureTheory
open scoped Topology

/-- The lag double sum: `Σ_{i,j<n} C_{|i−j|} = n C₀ + 2 Σ_{k=1}^{n−1} (n − k) C_k`. -/
theorem lag_double_sum (C : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, C (Nat.dist i j)
      = (n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k := by
  sorry

/-- Wide-sense stationarity gives the lag correlation for any ordered pair:
`E⟨v_i, v_j⟩ = C_{|i−j|}`. -/
theorem stationary_inner_dist {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → Ω → E) (C : ℕ → ℝ)
    (hStat : ∀ i k : ℕ, ∫ ω, inner ℝ (v i ω) (v (i + k) ω) ∂P = C k) (i j : ℕ) :
    ∫ ω, inner ℝ (v i ω) (v j ω) ∂P = C (Nat.dist i j) := by
  sorry

/-- **Triangular MSD identity from stationarity.** For wide-sense stationary velocities with
finite second moments, the ensemble mean-square displacement after `n` steps is
`dt² (n C₀ + 2 Σ_{k=1}^{n−1} (n − k) C_k)`. -/
theorem stationary_msd_triangular {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → Ω → E) (C : ℕ → ℝ) (dt : ℝ)
    (hL2 : ∀ i, MemLp (v i) 2 P)
    (hStat : ∀ i k : ℕ, ∫ ω, inner ℝ (v i ω) (v (i + k) ω) ∂P = C k) (n : ℕ) :
    ∫ ω, ‖dt • ∑ i ∈ range n, v i ω‖ ^ 2 ∂P
      = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) := by
  sorry

/-- **Discrete Einstein–Green–Kubo limit for stationary velocities.** The triangular identity
assumed in NE-31.1 is derived from wide-sense stationarity, so the long-time Einstein ratio of the
mean-square displacement tends to the discrete Green–Kubo sum. -/
theorem discrete_green_kubo_of_stationary {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → Ω → E) (C : ℕ → ℝ) {dt : ℝ}
    (hdt : 0 < dt) (hL2 : ∀ i, MemLp (v i) 2 P)
    (hStat : ∀ i k : ℕ, ∫ ω, inner ℝ (v i ω) (v (i + k) ω) ∂P = C k)
    (hSummable : Summable (fun k => ‖C k‖)) :
    Tendsto (fun n : ℕ => (∫ ω, ‖dt • ∑ i ∈ range n, v i ω‖ ^ 2 ∂P) / (6 * dt * n)) atTop
      (𝓝 (dt / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0))) := by
  sorry

end Coelestis.Nonequilibrium
