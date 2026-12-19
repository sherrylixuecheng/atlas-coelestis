import ContinuumMechanics.Elastostatics.Korn
import Mathlib.Tactic

/-!
# The second-derivative obstruction to rigid-free Korn estimates (EA-32)

A C² displacement with zero symmetric gradient everywhere has zero component
Hessian. Differentiate skew-symmetry of the gradient and commute the two
derivative indices; three applications return the same Hessian with opposite
sign. This is the local differential rigidity behind factoring out rigid motions.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn

/-- Zero symmetric gradient forces every component's second derivatives to vanish. -/
theorem zero_strain_component_hessian {n : ℕ} (u : Fin n → (Fin n → ℝ) → ℝ)
    (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hStrain : ∀ i j x, pd (u i) j x + pd (u j) i x = 0)
    (i j k : Fin n) (x : Fin n → ℝ) :
    pd (pd (u i) j) k x = 0 := by
  have hSkew (a b : Fin n) : pd (u a) b = -pd (u b) a := by
    funext y
    exact eq_neg_of_add_eq_zero_left (hStrain a b y)
  have hD (a b c : Fin n) : pd (pd (u a) b) c x = -pd (pd (u b) a) c x := by
    rw [hSkew a b]
    simp [pd, fderiv_neg]
  have hComm (a b c : Fin n) : pd (pd (u a) b) c x = pd (pd (u a) c) b x :=
    congrFun (pd_pd_comm (hu a) b c) x
  linarith [hD i j k, hComm j i k, hD j k i, hComm k j i, hD k i j, hComm i k j]

end Coelestis.Elasticity
