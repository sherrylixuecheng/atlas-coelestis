import Lightlike.Spacetime.RiccatiFocusing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
# GR-13 · Penrose singularity theorem through a causal-geometric interface

The normalized future null normals of the trapped surface form a nonempty compact type `N`.
Their initial null expansions are continuous and strictly negative. A generator of the future
horismos `J \ I`, with `J` and `I` the causal and chronological futures of the surface, has a
regular expansion satisfying the scalar null Raychaudhuri inequality up to its endpoint.
The coefficient `m > 0` is the screen dimension, ordinarily spacetime dimension minus two.

Under completeness the uniform focusing estimate puts the closed horismos in a compact affine
image of the normals. A timelike flow identifies the spacetime with `S × ℝ`, where `S` is a
connected noncompact Cauchy surface. Vertical timelike push-up and continuity give an open
projection of the horismos. Its compact image is then nonempty, open and closed in `S`,
forcing compactness of `S`. Thus some normal null geodesic has finite future affine endpoint.

The hypotheses supply the Lorentzian inputs: compact normalized normals, the normal endpoint
map and its affine domains, the closed causal and open chronological futures, the timelike
flow and its push-up property, and the representation of horismos points by normals with
regular expansion before their endpoints. The derivation of these inputs from global
hyperbolicity, the trapped-surface condition and null convergence is outside this module.
-/

namespace Coelestis.GeneralRelativity

open Set

/-- A null expansion with initial value at most `-a` cannot remain regular on `[0, L)`
beyond affine parameter `m / a`. -/
theorem penrose_affine_bound {θ dθ : ℝ → ℝ} {m a L : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hInitial : θ 0 ≤ -a)
    (hDeriv : ∀ t ∈ Ico 0 L, HasDerivAt θ (dθ t) t)
    (hRiccati : ∀ t ∈ Ico 0 L, dθ t ≤ -(θ t)^2 / m) :
    L ≤ m / a := by
  sorry

/-- A closed causal future minus its open chronological future projects onto an open subset
of the timelike-flow base whenever vertical timelike displacement pushes causal points
into the chronological future. -/
theorem penrose_horismos_projection_open {M S : Type*}
    [TopologicalSpace M] [TopologicalSpace S] (flow : S × ℝ ≃ₜ M)
    {J I : Set M} (hClosed : IsClosed J) (hOpen : IsOpen I) (hFuture : I ⊆ J)
    (hPushUp : ∀ (s : S) {a b : ℝ}, a < b → flow (s, a) ∈ J → flow (s, b) ∈ I) :
    IsOpen ((fun x => (flow.symm x).1) '' (J \ I)) := by
  sorry

/-- In the causal-geometric interface above, some normalized future null normal has a finite
upper endpoint of its maximal affine interval. `endpoint (v, t)` is used only at parameters
in the geodesic's domain; values of this total function outside that domain are immaterial. -/
theorem penrose_null_incomplete {M S N : Type*}
    [TopologicalSpace M] [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [TopologicalSpace N] [CompactSpace N] [Nonempty N]
    (flow : S × ℝ ≃ₜ M) {J I : Set M}
    (hNoncompact : ¬ IsCompact (univ : Set S))
    (hClosed : IsClosed J) (hOpen : IsOpen I) (hFuture : I ⊆ J)
    (hCausalNonempty : J.Nonempty) (hChronologicalProper : I ≠ univ)
    (hPushUp : ∀ (s : S) {a b : ℝ}, a < b → flow (s, a) ∈ J → flow (s, b) ∈ I)
    (endpoint : N × ℝ → M) (maxAffine : N → WithTop ℝ)
    (hAffinePositive : ∀ v, 0 < maxAffine v)
    (hEndpoint : ContinuousOn endpoint {p | 0 ≤ p.2 ∧ (p.2 : WithTop ℝ) < maxAffine p.1})
    {m : ℝ} (hm : 0 < m) (initial : N → ℝ)
    (hInitialContinuous : Continuous initial) (hTrapped : ∀ v, initial v < 0)
    (hGenerator : ∀ x ∈ J \ I, ∃ (v : N) (t : ℝ), 0 ≤ t ∧
      (t : WithTop ℝ) < maxAffine v ∧ endpoint (v, t) = x ∧
      ∃ θ dθ : ℝ → ℝ, θ 0 = initial v ∧
        (∀ u ∈ Ico 0 t, HasDerivAt θ (dθ u) u) ∧
        (∀ u ∈ Ico 0 t, dθ u ≤ -(θ u)^2 / m)) :
    ∃ v, 0 < maxAffine v ∧ maxAffine v < ⊤ := by
  sorry

end Coelestis.GeneralRelativity
