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

-- Arithmetic check only (uses no project theorem): for tetrafunctional junctions the limiting
-- phantom modulus ν θ (1 − 2/f) of `phantom_relaxed_shear_atTop` is half the affine value ν θ.
-- The theorem itself is applied to a connected network below.
example (ν θ : ℝ) : ν * θ * (1 - 2 / 4) = ν * θ / 2 := by ring

/-! ### `phantom_relaxed_shear` on a connected network with junction relaxation -/

open MeasureTheory

/-- Two junctions joined by two parallel strands (the PS-55 test network). -/
private def pTail : Fin 2 → Fin 2 := fun _ => 0
private def pHead : Fin 2 → Fin 2 := fun _ => 1

private theorem pConnected (j : Fin 2) :
    Relation.EqvGen (TubeStrandAdjacent pTail pHead) 0 j := by
  fin_cases j
  · exact .refl _
  · exact .rel _ _ ⟨0, rfl, rfl⟩

/-- Two equally likely sample points. -/
private noncomputable def twoPoint : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

/-- Shear displacements `Y_e(ω) = [e = ω]`: covariance `(1/2) δ_ej`. -/
private def pY (e : Fin 2) (ω : Fin 2) : ℝ := if e = ω then 1 else 0

private theorem pY_cov (e j : Fin 2) :
    (∫ ω, pY e ω * pY j ω ∂twoPoint.toMeasure) = if e = j then 1 / 2 else 0 := by
  rw [PMF.integral_eq_sum]
  fin_cases e <;> fin_cases j <;>
    simp [twoPoint, PMF.ofFintype_apply, pY, Fin.sum_univ_two] <;> norm_num

/-- PS-12.1 on a network whose junctions can relax: bifunctional junctions (`f = 2`), two strands,
`b = 1/2`, `V = 1`. The relaxed shear energy change is
`(2/1) θ (1 − 2/2 + 1/2) γ²/2 = θ γ²/2`, which is non-zero. -/
example (θ γ : ℝ) :
    θ / (2 * (1 / 2) * 1) * (∫ ω,
      phantomRelaxedCost pTail pHead (WithLp.toLp 2 (fun e => (0 : ℝ) + γ * pY e ω)) -
      phantomRelaxedCost pTail pHead (WithLp.toLp 2 (fun _ => (0 : ℝ))) ∂twoPoint.toMeasure) =
      (Fintype.card (Fin 2) : ℝ) / 1 * θ * (1 - 2 / 2 + 1 / (Fintype.card (Fin 2) : ℝ)) *
        γ ^ 2 / 2 :=
  phantom_relaxed_shear pTail pHead 0 pConnected 2 θ 1 (1 / 2) γ (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) twoPoint.toMeasure (fun _ _ => 0) pY
    (fun _ _ => Integrable.of_finite) (fun _ _ => Integrable.of_finite)
    (fun _ _ => by simp) pY_cov

end Coelestis.SoftMatter
