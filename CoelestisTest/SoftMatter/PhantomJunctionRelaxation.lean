import Coelestis.SoftMatter.PhantomJunctionRelaxation

/-! PS-12 · A self-loop has no endpoint displacement and retains its full strand energy. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private def endpoint : Unit → Unit := id

example :
    IsLeast (Set.range (phantomJunctionCost endpoint endpoint (WithLp.toLp 2 (fun _ => 2))))
      (phantomRelaxedCost endpoint endpoint (WithLp.toLp 2 (fun _ => 2))) :=
  phantom_junction_minimum _ _ _

example (u : Unit → ℝ) :
    phantomJunctionCost endpoint endpoint (WithLp.toLp 2 (fun _ => 2)) u = 4 := by
  have hd : phantomEuclideanDifference endpoint endpoint u = 0 := by
    change WithLp.toLp 2 (phantomJunctionDifference endpoint endpoint u) = 0
    have hz : phantomJunctionDifference endpoint endpoint u = 0 := by
      funext e
      exact sub_self _
    rw [hz]
    rfl
  unfold phantomJunctionCost
  rw [hd, add_zero, EuclideanSpace.real_norm_sq_eq]
  norm_num

-- PS-12.3: for tetrafunctional junctions the limiting phantom modulus
-- ν θ (1 − 2/f) of `phantom_relaxed_shear_atTop` is half the affine value ν θ.
example (ν θ : ℝ) : ν * θ * (1 - 2 / 4) = ν * θ / 2 := by ring

end Coelestis.SoftMatter
