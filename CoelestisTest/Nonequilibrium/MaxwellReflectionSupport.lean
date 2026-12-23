import Coelestis.Nonequilibrium.MaxwellReflectionSupport

/-! NE-52 · Tests for `maxwell_reflection_all_pairs`.

Witness: `L = −|v|²/2` (BoltzmannGaussian's centered Maxwellian exponent) is continuous and
balanced at every reflection, so the almost-everywhere hypothesis holds for every collision
measure; the theorem is then applied to the concrete elastic pair `(e₁, −e₁) → (e₂, −e₂)`.
The collision measure `μ` is left as an arbitrary open-positive measure: the
hypothesis on it is discharged pointwise, independently of the choice. -/

set_option autoImplicit false
open Set Filter Topology
open BoltzmannGaussian MeasureTheory
namespace Coelestis.Nonequilibrium

example (v w : Velocity3) (ω : Direction3) :
    ‖postVelocity v w ω‖ ^ 2 + ‖postPartnerVelocity v w ω‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 :=
  postVelocity_energy v w ω

-- Known answer: the exponent at speed 2 is −2.
example : centeredMaxwellianExponent (EuclideanSpace.single 0 2) = -2 := by
  norm_num [centeredMaxwellianExponent]

example (μ : Measure (Velocity3 × Velocity3 × Direction3)) [μ.IsOpenPosMeasure] :
    centeredMaxwellianExponent (EuclideanSpace.single 0 1) +
        centeredMaxwellianExponent (-EuclideanSpace.single 0 1) =
      centeredMaxwellianExponent (EuclideanSpace.single 1 1) +
        centeredMaxwellianExponent (-EuclideanSpace.single 1 1) := by
  refine maxwell_reflection_all_pairs μ centeredMaxwellianExponent ?_ ?_ _ _ _ _ ?_ ?_
  · unfold centeredMaxwellianExponent
    fun_prop
  · exact ae_of_all μ fun p =>
      (centeredMaxwellianExponent_pair_invariant p.1 p.2.1 p.2.2).symm
  · simp
  · simp

end Coelestis.Nonequilibrium
