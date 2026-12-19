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

private theorem metricMomentum_eq {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x v : Fin n → ℝ)
    (hsym : ∀ i j, g x i j = g x j i) (i : Fin n) :
    metricMomentum g x v i = ∑ j, g x i j * v j := by
  let e : Fin n → ℝ := Pi.single i 1
  have hv (j : Fin n) : HasDerivAt (fun s : ℝ ↦ v j + s * e j) (e j) 0 := by
    simpa only [id_eq, one_mul] using
      HasDerivAt.const_add (v j) ((hasDerivAt_id (0 : ℝ)).mul_const (e j))
  have hprod (j k : Fin n) :
      HasDerivAt (fun s : ℝ ↦ g x j k * (v j + s * e j) * (v k + s * e k))
        (g x j k * e j * v k + g x j k * v j * e k) 0 := by
    simpa only [zero_mul, add_zero] using
      ((hv j).const_mul (g x j k)).fun_mul (hv k)
  have hd := ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hprod j k).const_mul (1 / 2 : ℝ)).deriv
  have hfirst : (∑ j, ∑ k, g x j k * e j * v k) = ∑ k, g x i k * v k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [e, Pi.single_apply, mul_ite, ite_mul]
  have hsecond : (∑ j, ∑ k, g x j k * v j * e k) = ∑ j, g x i j * v j := by
    apply Finset.sum_congr rfl
    intro j _
    simp [e, Pi.single_apply, hsym j i, mul_ite]
  unfold metricMomentum metricEnergy
  change deriv (fun s : ℝ ↦ (1 / 2) * ∑ j, ∑ k,
    g x j k * (v j + s * e j) * (v k + s * e k)) 0 = _
  simp only [hd, Finset.sum_add_distrib, hfirst, hsecond]
  ring

private theorem metricPositionDerivative {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x v : Fin n → ℝ)
    (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ)
    (hg : ∀ j k, HasFDerivAt (fun y ↦ g y j k) (dg j k) x) (i : Fin n) :
    deriv (fun s : ℝ ↦ metricEnergy g (x + s • Pi.single i 1) v) 0 =
      (1 / 2) * ∑ j, ∑ k, dg j k (Pi.single i 1) * v j * v k := by
  let e : Fin n → ℝ := Pi.single i 1
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
    simpa only [id_eq, one_smul] using
      HasDerivAt.const_add x ((hasDerivAt_id (0 : ℝ)).smul_const e)
  have hcoef (j k : Fin n) : HasDerivAt (fun s : ℝ ↦ g (x + s • e) j k) (dg j k e) 0 :=
    (hg j k).comp_hasDerivAt_of_eq 0 hline (by simp)
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ ((hcoef j k).mul_const (v j)).mul_const (v k)
  exact (hsum.const_mul (1 / 2 : ℝ)).deriv

/-- Christoffel symbol of the first kind, with the free index lowered. -/
noncomputable def metricChristoffelLower {n : ℕ}
    (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ) (i j k : Fin n) : ℝ :=
  (1 / 2) * (dg i k (Pi.single j 1) + dg i j (Pi.single k 1) - dg j k (Pi.single i 1))

/-- Contract the lower-index Christoffel coefficients against two copies of a velocity. -/
lemma metricChristoffelLower_contract {n : ℕ}
    (dg : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (∑ j, ∑ k, metricChristoffelLower dg i j k * v j * v k) =
      (∑ j, dg i j v * v j) -
        (1 / 2) * ∑ j, ∑ k, dg j k (Pi.single i 1) * v j * v k := by
  let A := fun j k ↦ dg i j (Pi.single k 1) * v k * v j
  have hsum : (∑ j, ∑ k, A j k) = ∑ j, dg i j v * v j := by
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    rw [← Finset.sum_mul]
    congr 1
    have hv : (∑ k, v k • (Pi.single k 1 : Fin n → ℝ)) = v := by
      ext k
      simp [Pi.single_apply]
    calc
      (∑ k, dg i j (Pi.single k 1) * v k) =
          dg i j (∑ k, v k • (Pi.single k 1 : Fin n → ℝ)) := by
        simp [map_sum, mul_comm]
      _ = dg i j v := congrArg (dg i j) hv
  have hA :
      (∑ j, ∑ k, dg i k (Pi.single j 1) * v j * v k) = ∑ j, ∑ k, A j k :=
    Finset.sum_comm
  have hB :
      (∑ j, ∑ k, dg i j (Pi.single k 1) * v j * v k) = ∑ j, ∑ k, A j k := by
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by unfold A; ring
  have hsplit : (∑ j, ∑ k, metricChristoffelLower dg i j k * v j * v k) =
      (1 / 2) * (∑ j, ∑ k, dg i k (Pi.single j 1) * v j * v k) +
      (1 / 2) * (∑ j, ∑ k, dg i j (Pi.single k 1) * v j * v k) -
      (1 / 2) * (∑ j, ∑ k, dg j k (Pi.single i 1) * v j * v k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      unfold metricChristoffelLower
      ring
  rw [hsplit, hA, hB, hsum]
  ring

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
  have hp : (fun s ↦ metricMomentum g (q s) (v s) i) =
      fun s ↦ ∑ j, g (q s) i j * v s j := by
    funext s
    exact metricMomentum_eq g (q s) (v s) (hsym (q s)) i
  have hd (j : Fin n) : HasDerivAt (fun s ↦ g (q s) i j * v s j)
      (dg i j (v t) * v t j + g (q t) i j * a j) t :=
    ((hg i j).comp_hasDerivAt t hq).fun_mul (hv j)
  rw [hp, (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hd j).deriv,
    Finset.sum_add_distrib, metricPositionDerivative g (q t) (v t) dg hg,
    metricChristoffelLower_contract]
  ring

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
  let z : Fin n → ℝ := fun i ↦ a i + ∑ j, ∑ k, christoffel i j k * v t j * v t k
  have hresidual (i : Fin n) :
      deriv (fun s ↦ metricMomentum g (q s) (v s) i) t -
        deriv (fun s : ℝ ↦ metricEnergy g (q t + s • Pi.single i 1) (v t)) 0 =
      ∑ l, g (q t) i l * z l := by
    rw [metricEnergy_eulerLagrange g q v a t dg hsym hg hq hv]
    simp only [z, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [← mul_assoc, ← Finset.sum_mul, hlower]
  constructor
  · intro hel
    have hz : z = 0 := hnondegenerate (by
      funext i
      simp [← hresidual i, hel i])
    exact fun i ↦ congrFun hz i
  · intro hz i
    apply sub_eq_zero.mp
    rw [hresidual]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [show z l = 0 from hz l, mul_zero]

end Coelestis.GeneralRelativity
