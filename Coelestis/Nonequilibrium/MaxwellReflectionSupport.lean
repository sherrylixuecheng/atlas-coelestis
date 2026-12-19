import Mathlib
import BoltzmannGaussian.RawCollisionGeometry

/-!
# NE-19 · From almost-everywhere reflection balance to every elastic pair

Reuse BoltzmannGaussian's three-dimensional collision map. A continuous
log density and full support of the collision measure upgrade the equality
case to every direction. For a nontrivial change the normalized velocity
increment is precisely a reflecting direction. No lower bound on the
density of the measure is needed beyond positivity on nonempty open sets.
-/

set_option autoImplicit false
open Set Filter Topology
open BoltzmannGaussian MeasureTheory
namespace Coelestis.Nonequilibrium

/-- No angular parametrization gap remains between the reflection map
and the conservation-law formulation of the collision invariant. -/
theorem maxwell_reflection_all_pairs
    (μ : Measure (Velocity3 × Velocity3 × Direction3)) [μ.IsOpenPosMeasure]
    (L : Velocity3 → ℝ) (hL : Continuous L)
    (h : ∀ᵐ p ∂μ, L p.1 + L p.2.1 = L (postVelocity p.1 p.2.1 p.2.2) +
      L (postPartnerVelocity p.1 p.2.1 p.2.2))
    (v w a b : Velocity3) (hm : v+w = a+b)
    (he : ‖v‖^2 + ‖w‖^2 = ‖a‖^2 + ‖b‖^2) :
    L v + L w = L a + L b := by
  let balanced : Set (Velocity3 × Velocity3 × Direction3) :=
    {p | L p.1 + L p.2.1 =
      L (postVelocity p.1 p.2.1 p.2.2) + L (postPartnerVelocity p.1 p.2.1 p.2.2)}
  have hclosed : IsClosed balanced := by
    apply isClosed_eq
    · fun_prop
    · unfold postVelocity postPartnerVelocity collisionShift
      fun_prop
  have hfull : balanced = univ := hclosed.ae_eq_univ_iff_eq.mp (by
    filter_upwards [h] with p hp
    simp [balanced, hp])
  let d := a - v
  have ha : v + d = a := by dsimp [d]; abel
  have hw : b + d = w := by
    apply add_left_cancel (a := v)
    calc
      v + (b + d) = (v + d) + b := by abel
      _ = v + w := ha ▸ hm.symm
  have hb : w - d = b := by rw [← hw, add_sub_cancel_right]
  by_cases hd : d = 0
  · simpa only [hd, add_zero, sub_zero] using congrArg₂ (fun x y => L x + L y) ha hb
  -- The displacement is orthogonal to the difference between the incoming
  -- tagged velocity and the outgoing partner.
  have horthogonal : inner ℝ (b - v) d = 0 := by
    have henergy :
        ‖v‖ ^ 2 + ‖b + d‖ ^ 2 = ‖v + d‖ ^ 2 + ‖b‖ ^ 2 := by
      simpa only [ha, hw] using he
    rw [norm_add_sq_real, norm_add_sq_real] at henergy
    rw [inner_sub_left]
    linarith only [henergy]
  let ω : Direction3 :=
    ⟨NormedSpace.normalize d, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hd)⟩
  have hprojection : inner ℝ (w - v) (ω : Velocity3) = ‖d‖ := by
    change inner ℝ (w - v) (NormedSpace.normalize d) = ‖d‖
    rw [show w - v = (b - v) + d by rw [← hw]; abel,
      NormedSpace.normalize, real_inner_smul_right, inner_add_left, horthogonal, zero_add,
      real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hd]
  have hshift : collisionShift v w ω = d := by
    rw [collisionShift, hprojection]
    exact NormedSpace.norm_smul_normalize d
  have hp : (v, w, ω) ∈ balanced := by rw [hfull]; exact mem_univ _
  change L v + L w = L (postVelocity v w ω) + L (postPartnerVelocity v w ω) at hp
  simpa only [postVelocity, postPartnerVelocity, hshift, ha, hb] using hp

end Coelestis.Nonequilibrium
