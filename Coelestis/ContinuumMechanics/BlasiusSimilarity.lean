import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# FL-23 · Blasius similarity reduction

For a steady incompressible flat-plate boundary layer with no imposed pressure
gradient, use the similarity variable `η = y / δ(x)` and the usual velocity
ansatz from stream function `U δ(x) f(η)`. The scale has
`δ² = ν x / U` and `δ' = δ / (2 x)` at the point under consideration.
The first three derivatives of the profile justify the chain rule. Continuity
holds identically, and the streamwise momentum equation is equivalent to the
coefficient-one-half Blasius equation. The boundary conditions and existence
of a similarity profile are separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Streamwise velocity of the Blasius ansatz. -/
noncomputable def blasiusSimilarityU (U : ℝ) (δ f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  U * f' (y / δ x)

/-- Transverse velocity of the Blasius ansatz. -/
noncomputable def blasiusSimilarityV (U : ℝ) (δ f f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  let η := y / δ x
  U * (δ x / (2 * x)) * (η * f' η - f η)

/-- The similarity velocities solve continuity. The zero-pressure-gradient momentum
equation is equivalent pointwise to the Blasius profile equation. -/
theorem blasius_similarity_reduction (U ν x y : ℝ) (δ f f' f'' f''' : ℝ → ℝ)
    (hU : 0 < U) (_hν : 0 < ν) (hx : 0 < x) (hδ : 0 < δ x)
    (hscale : δ x ^ 2 = ν * x / U)
    (hscale' : HasDerivAt δ (δ x / (2 * x)) x)
    (hf : ∀ η, HasDerivAt f (f' η) η)
    (hf' : ∀ η, HasDerivAt f' (f'' η) η)
    (hf'' : ∀ η, HasDerivAt f'' (f''' η) η) :
    let η := y / δ x
    let u := blasiusSimilarityU U δ f'
    let v := blasiusSimilarityV U δ f f'
    deriv (fun a => u a y) x + deriv (v x) y = 0 ∧
      (u x y * deriv (fun a => u a y) x + v x y * deriv (u x) y =
        ν * deriv (deriv (u x)) y ↔ f''' η + f η * f'' η / 2 = 0) := by
  dsimp only
  let η := y / δ x
  have hηx : HasDerivAt (fun a => y / δ a) (-(η / (2 * x))) x := by
    refine ((hasDerivAt_const x y).div hscale' hδ.ne').congr_deriv ?_
    dsimp [η]
    field_simp
    ring
  have hηy (b : ℝ) : HasDerivAt (fun a => a / δ x) (1 / δ x) b := by
    exact (hasDerivAt_id b).div_const (δ x)
  have hux : deriv (fun a => blasiusSimilarityU U δ f' a y) x =
      U * (f'' η * -(η / (2 * x))) :=
    (((hf' η).comp x hηx).const_mul U).deriv
  have huy (b : ℝ) : deriv (blasiusSimilarityU U δ f' x) b =
      U * (f'' (b / δ x) * (1 / δ x)) :=
    (((hf' (b / δ x)).comp b (hηy b)).const_mul U).deriv
  have huyy : deriv (deriv (blasiusSimilarityU U δ f' x)) y =
      U * (f''' η * (1 / δ x) * (1 / δ x)) := by
    rw [show deriv (blasiusSimilarityU U δ f' x) = _ from funext huy]
    exact ((((hf'' η).comp y (hηy y)).mul_const (1 / δ x)).const_mul U).deriv
  have hvy : deriv (blasiusSimilarityV U δ f f' x) y =
      U * (δ x / (2 * x)) *
        ((1 / δ x) * f' η + η * (f'' η * (1 / δ x)) - f' η * (1 / δ x)) := by
    exact ((((hηy y).mul ((hf' η).comp y (hηy y))).sub ((hf η).comp y (hηy y))).const_mul
      (U * (δ x / (2 * x)))).deriv
  rw [hux, hvy, huy, huyy]
  change _ = 0 ∧
    (U * f' η * (U * (f'' η * -(η / (2 * x)))) +
      U * (δ x / (2 * x)) * (η * f' η - f η) * (U * (f'' η * (1 / δ x))) =
      ν * (U * (f''' η * (1 / δ x) * (1 / δ x))) ↔ _)
  have hc : ν * (U * (1 / δ x) * (1 / δ x)) = U ^ 2 / x := by
    have hs : δ x ^ 2 * U = ν * x := (eq_div_iff hU.ne').1 hscale
    field_simp
    nlinarith [congrArg (fun a => U * a) hs]
  constructor
  · field_simp
    ring
  · have hres :
        U * f' η * (U * (f'' η * -(η / (2 * x)))) +
          U * (δ x / (2 * x)) * (η * f' η - f η) * (U * (f'' η * (1 / δ x))) -
          ν * (U * (f''' η * (1 / δ x) * (1 / δ x))) =
          -(U ^ 2 / x) * (f''' η + f η * f'' η / 2) := by
      rw [show ν * (U * (f''' η * (1 / δ x) * (1 / δ x))) =
        f''' η * (ν * (U * (1 / δ x) * (1 / δ x))) by ring, hc]
      field_simp
      ring
    rw [← sub_eq_zero, hres]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
      (div_ne_zero (pow_ne_zero _ hU.ne') hx.ne')),
      fun h => mul_eq_zero.mpr (Or.inr h)⟩

end Coelestis.ContinuumMechanics
