import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Ring

/-!
# GR-04: the coordinate Euler–Lagrange equation for metric energy

On finite-dimensional real coordinates the kinetic Lagrangian is half the metric square
of the velocity. Symmetry identifies the velocity derivative with the metric-lowered
velocity. The chain and product rules for that momentum give the lowered Christoffel
expression at a curve point. A nondegenerate metric then gives the usual raised-index
equation for an affine parameter.

The results use pointwise metric and curve derivatives. Fixed-endpoint stationarity
of the integrated action, chart transitions, and an intrinsic manifold construction
of the connection are outside this coordinate result.
-/

open scoped BigOperators

namespace Coelestis.GeneralRelativity

/-- Kinetic Lagrangian in finite-dimensional coordinates. -/
noncomputable def metricEnergy {n : ℕ} (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x v : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, g x i j * v i * v j

/-- A directional derivative of the kinetic Lagrangian with respect to velocity. -/
noncomputable def metricMomentum {n : ℕ} (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  deriv (fun s : ℝ ↦ metricEnergy g x (v + s • Pi.single i 1)) 0

/-- Christoffel symbol of the first kind, with the free index lowered. -/
noncomputable def metricChristoffelLower {n : ℕ}
    (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ) (i j k : Fin n) : ℝ :=
  (1 / 2) * (dg i k (Pi.single j 1) + dg i j (Pi.single k 1) - dg j k (Pi.single i 1))

/-- The coordinate Euler–Lagrange residual of the metric energy is the covariant
geodesic residual with its index lowered. The hypotheses supply symmetry, the Fréchet derivative
of each metric coefficient at the curve point, and the curve's velocity and acceleration. -/
theorem metricEnergy_eulerLagrange {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ) (q v : ℝ → Fin n → ℝ)
    (a : Fin n → ℝ) (t : ℝ) (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (hsym : ∀ x i j, g x i j = g x j i)
    (hg : ∀ j k, HasFDerivAt (fun y ↦ g y j k) (dg j k) (q t))
    (hq : HasDerivAt q (v t) t) (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (a j) t)
    (i : Fin n) :
    deriv (fun s ↦ metricMomentum g (q s) (v s) i) t -
        deriv (fun s : ℝ ↦ metricEnergy g (q t + s • Pi.single i 1) (v t)) 0 =
      (∑ j, g (q t) i j * a j) +
        ∑ j, ∑ k, metricChristoffelLower dg i j k * v t j * v t k := by
  sorry

/-- For a nondegenerate metric, vanishing Euler–Lagrange residual is equivalent to the
affinely parametrized coordinate geodesic equation. The supplied raised Christoffel symbols
lower to the specified metric derivatives under the metric matrix at the curve point. -/
theorem metricEnergy_eulerLagrange_iff_geodesic {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ) (q v : ℝ → Fin n → ℝ)
    (a : Fin n → ℝ) (t : ℝ) (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (christoffel : Fin n → Fin n → Fin n → ℝ)
    (hsym : ∀ x i j, g x i j = g x j i)
    (hg : ∀ j k, HasFDerivAt (fun y ↦ g y j k) (dg j k) (q t))
    (hq : HasDerivAt q (v t) t) (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (a j) t)
    (hnondegenerate : Function.Injective (fun z : Fin n → ℝ ↦
      fun i ↦ ∑ j, g (q t) i j * z j))
    (hlower : ∀ i j k, (∑ l, g (q t) i l * christoffel l j k) =
      metricChristoffelLower dg i j k) :
    (∀ i, deriv (fun s ↦ metricMomentum g (q s) (v s) i) t =
      deriv (fun s : ℝ ↦ metricEnergy g (q t + s • Pi.single i 1) (v t)) 0) ↔
    ∀ i, a i + ∑ j, ∑ k, christoffel i j k * v t j * v t k = 0 := by
  sorry

end Coelestis.GeneralRelativity
