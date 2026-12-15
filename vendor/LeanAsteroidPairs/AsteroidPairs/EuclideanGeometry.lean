module

public import AsteroidPairs.AngularMomentumBudget
public import AsteroidPairs.AngularMomentum
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

public section

/-!
# Euclidean metrics for physical asteroid-pair certificates

Cartesian coordinates still use Fin 3 → ℝ internally for algebra and the
derivative/acceleration equations. Physical separations, relative speeds,
torque budgets and angular momenta are measured in EuclideanSpace ℝ (Fin 3),
which has the L² norm. The conversion is explicit and linear.

This layer proves the unit-constant geometric cross-product inequality
*in the Euclidean norm*, converts derivatives to that norm without
inflating the torque budget, and connects the physics to the previously
verified abstract no-encounter criterion.

All results are conditional on stated trajectory dynamics, initial lower
bounds and universal torque envelopes; no asteroid observations are used.
-/

open Matrix WithLp InnerProductGeometry
open scoped RealInnerProductSpace

namespace AsteroidPairs

/-- A genuine L² / Euclidean physical 3-vector. -/
abbrev PhysicalVec3 := EuclideanSpace ℝ (Fin 3)

/-- Interpret Cartesian coordinates as a Euclidean-normed physical vector. -/
def toPhysicalVec3 (q : Vec3) : PhysicalVec3 := WithLp.toLp ((2 : ℕ) : ENNReal) q

/-- Physical L² representation is additive, without a norm conversion. -/
@[simp] theorem toPhysicalVec3_add (q v : Vec3) :
    toPhysicalVec3 (q + v) = toPhysicalVec3 q + toPhysicalVec3 v := by
  rfl

/-- Physical L² representation commutes with real scalar action. -/
@[simp] theorem toPhysicalVec3_smul (c : ℝ) (q : Vec3) :
    toPhysicalVec3 (c • q) = c • toPhysicalVec3 q := by
  rfl

/-- The Cartesian-to-physical Euclidean map preserves the zero vector.
This also makes the property available to downstream modules, where
the body of `toPhysicalVec3` is deliberately opaque. -/
@[simp] theorem toPhysicalVec3_zero : toPhysicalVec3 (0 : Vec3) = 0 := by
  rfl

/-- Cartesian coordinates are unchanged componentwise by the
conversion to the Euclidean-normed physical vector representation. -/
@[simp] theorem toPhysicalVec3_apply (q : Vec3) (i : Fin 3) :
    toPhysicalVec3 q i = q i := by
  rfl

/-- The physical coordinate conversion is the canonical continuous
linear equivalence, enabling regularity transfer without unfolding. -/
theorem toPhysicalVec3_eq_continuousLinearEquiv (q : Vec3) :
    toPhysicalVec3 q =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm) q := by
  rfl

/-- The inverse conversion returns the original Cartesian vector. -/
@[simp] theorem ofLp_toPhysicalVec3 (q : Vec3) :
    WithLp.ofLp (toPhysicalVec3 q) = q := by
  rfl

/-- Euclidean angular momentum as a cross product, with no norm ambiguity. -/
def physicalCross (q v : PhysicalVec3) : PhysicalVec3 :=
  WithLp.toLp 2 (WithLp.ofLp q ⨯₃ WithLp.ofLp v)

/-- The standard sharp Euclidean cross-product inequality; the coefficient
is exactly 1, not the 2 required for certain supremum-norm estimates. -/
theorem euclidean_cross_norm_le
    (q v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (WithLp.ofLp q ⨯₃ WithLp.ofLp v)‖ ≤ ‖q‖ * ‖v‖ := by
  rw [InnerProductGeometry.norm_ofLp_crossProduct]
  calc
    ‖q‖ * ‖v‖ * Real.sin (angle q v) ≤ (‖q‖ * ‖v‖) * 1 := by
      exact mul_le_mul_of_nonneg_left (Real.sin_le_one _)
        (mul_nonneg (norm_nonneg q) (norm_nonneg v))
    _ = ‖q‖ * ‖v‖ := mul_one _

/-- Export the sharp physical cross-product inequality through the opaque
\`physicalCross\` definition, so downstream modules can use it without
unfolding the originating module. -/
theorem physicalCross_norm_le (q v : PhysicalVec3) :
    ‖physicalCross q v‖ ≤ ‖q‖ * ‖v‖ := by
  change ‖WithLp.toLp 2 (WithLp.ofLp q ⨯₃ WithLp.ofLp v)‖ ≤ ‖q‖ * ‖v‖
  exact euclidean_cross_norm_le q v

/-- The sharp Euclidean cross-product norm bound in the Cartesian
interface. The two norms on the right are both physical L² norms, not
the ambient Pi/sup norm of the Cartesian representation. -/
theorem euclidean_cross_norm_le_cartesian (q v : Vec3) :
    ‖toPhysicalVec3 (q ⨯₃ v)‖ ≤
      ‖toPhysicalVec3 q‖ * ‖toPhysicalVec3 v‖ := by
  simpa only [toPhysicalVec3, ofLp_toLp, Nat.cast_ofNat] using
    (euclidean_cross_norm_le (toPhysicalVec3 q) (toPhysicalVec3 v))

/-- A physical Euclidean event-exclusion certificate automatically
discharges the cross-product norm hypothesis of R001. -/
theorem euclidean_no_close_slow_from_angular_budget
    (q v : ℝ → Vec3) (window : Set ℝ) (t₀ : ℝ)
    (d speedLimit hmin budget : ℝ)
    (hd : 0 ≤ d) (hspeed : 0 ≤ speedLimit)
    (hinit : hmin ≤ ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖)
    (hvariation : ∀ t ∈ window,
      ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀) -
        toPhysicalVec3 (q t ⨯₃ v t)‖ ≤ budget)
    (hgap : d * speedLimit + budget < hmin) :
    ∀ t ∈ window,
      ¬(‖toPhysicalVec3 (q t)‖ ≤ d ∧
        ‖toPhysicalVec3 (v t)‖ ≤ speedLimit) := by
  apply no_close_slow_from_angular_budget
    (fun t => toPhysicalVec3 (q t))
    (fun t => toPhysicalVec3 (v t))
    (fun t => toPhysicalVec3 (q t ⨯₃ v t))
    window t₀ d speedLimit hmin budget hd hspeed hinit hvariation
  · intro t ht
    simpa only [toPhysicalVec3, ofLp_toLp, Nat.cast_ofNat] using
      (euclidean_cross_norm_le (toPhysicalVec3 (q t)) (toPhysicalVec3 (v t)))
  · exact hgap

/-- Differentiation commutes with the continuous linear equivalence
between Cartesian coordinates and Euclidean physical vectors. -/
theorem hasDerivAt_toPhysicalVec3
    (f : ℝ → Vec3) (f' : Vec3) (t : ℝ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ => toPhysicalVec3 (f τ)) (toPhysicalVec3 f') t := by
  let e : Vec3 →L[ℝ] PhysicalVec3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have he := e.hasFDerivAt.comp_hasDerivAt t hf
  change HasDerivAt (fun τ => toPhysicalVec3 (f τ)) (toPhysicalVec3 f') t at he
  exact he

/-- A Euclidean bound on the vector derivative produces a Euclidean
finite-time variation bound with the same K: no sup-norm conversion loss. -/
theorem euclidean_norm_variation_le
    (H torque : ℝ → Vec3) (window : Set ℝ) (K : ℝ)
    (hconvex : Convex ℝ window)
    (hder : ∀ t ∈ window, HasDerivAt H (torque t) t)
    (hbound : ∀ t ∈ window, ‖toPhysicalVec3 (torque t)‖ ≤ K)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ window) (ht : t ∈ window) :
    ‖toPhysicalVec3 (H t) - toPhysicalVec3 (H t₀)‖ ≤
      K * ‖t - t₀‖ := by
  exact hconvex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hasDerivAt_toPhysicalVec3 H (torque x) x (hder x hx)).hasDerivWithinAt)
    hbound ht₀ ht

/-- Model-consistent Euclidean angular-momentum evolution under a uniform
bound on the Euclidean norm of external tidal and NG torques. -/
theorem RelativeModel.euclideanAngularMomentum_variation_le
    (p : RelativeModel)
    (q v : ℝ → Vec3) (states : ℝ → RelativeState)
    (window : Set ℝ) (K : ℝ)
    (hconvex : Convex ℝ window)
    (hsep : ∀ t ∈ window, (states t).separation = q t)
    (hq : ∀ t ∈ window, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ window, HasDerivAt v (p.acceleration t (states t)) t)
    (hbound : ∀ t ∈ window,
      ‖toPhysicalVec3 (q t ⨯₃ p.tidal t (q t) +
          q t ⨯₃ (p.ngSecond t - p.ngFirst t))‖ ≤ K)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ window) (ht : t ∈ window) :
    ‖toPhysicalVec3 (relativeAngularMomentum q v t) -
      toPhysicalVec3 (relativeAngularMomentum q v t₀)‖ ≤
      K * ‖t - t₀‖ := by
  exact euclidean_norm_variation_le
    (relativeAngularMomentum q v)
    (fun x => q x ⨯₃ p.tidal x (q x) +
      q x ⨯₃ (p.ngSecond x - p.ngFirst x))
    window K hconvex
    (fun x hx => p.relativeAngularMomentum_hasDerivAt q v (states x) x
      (hsep x hx) (hq x hx) (hv x hx))
    hbound t₀ t ht₀ ht

/-- End-to-end *conditional* Euclidean exclusion on a convex time window.
No factor 2 or other norm-change penalty is introduced. The torque envelope,
uniform time horizon, and initial momentum lower bound remain hypotheses,
not yet certified from observations and astronomical uncertainties. -/
theorem RelativeModel.euclidean_excludes_close_slow
    (p : RelativeModel)
    (q v : ℝ → Vec3) (states : ℝ → RelativeState)
    (window : Set ℝ) (t₀ : ℝ)
    (d speedLimit hmin K T : ℝ)
    (hd : 0 ≤ d) (hspeed : 0 ≤ speedLimit) (hK : 0 ≤ K)
    (ht₀ : t₀ ∈ window)
    (hconvex : Convex ℝ window)
    (hsep : ∀ t ∈ window, (states t).separation = q t)
    (hq : ∀ t ∈ window, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ window, HasDerivAt v (p.acceleration t (states t)) t)
    (hbound : ∀ t ∈ window,
      ‖toPhysicalVec3 (q t ⨯₃ p.tidal t (q t) +
          q t ⨯₃ (p.ngSecond t - p.ngFirst t))‖ ≤ K)
    (htime : ∀ t ∈ window, ‖t - t₀‖ ≤ T)
    (hinit : hmin ≤ ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖)
    (hgap : d * speedLimit + K * T < hmin) :
    ∀ t ∈ window,
      ¬(‖toPhysicalVec3 (q t)‖ ≤ d ∧
        ‖toPhysicalVec3 (v t)‖ ≤ speedLimit) := by
  apply euclidean_no_close_slow_from_angular_budget
    q v window t₀ d speedLimit hmin (K * T) hd hspeed hinit
  · intro t ht
    have hvar := p.euclideanAngularMomentum_variation_le
      q v states window K hconvex hsep hq hv hbound t₀ t ht₀ ht
    calc
      ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀) - toPhysicalVec3 (q t ⨯₃ v t)‖ =
          ‖toPhysicalVec3 (relativeAngularMomentum q v t) -
            toPhysicalVec3 (relativeAngularMomentum q v t₀)‖ := by
              simp only [relativeAngularMomentum_apply]
              exact norm_sub_rev
                (toPhysicalVec3 (q t₀ ⨯₃ v t₀))
                (toPhysicalVec3 (q t ⨯₃ v t))
      _ ≤ K * ‖t - t₀‖ := hvar
      _ ≤ K * T := mul_le_mul_of_nonneg_left (htime t ht) hK
  · exact hgap

end AsteroidPairs
