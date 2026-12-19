import CoelestisStatements.SoftMatter.PhantomProjectedShear
import CoelestisStatements.SoftMatter.PhantomRubberModes

/-!
# PS-12 · Relaxing Gaussian network junctions

For strands with a common quadratic stiffness, minimize the squared strand
offset over endpoint differences. The residual lies in the orthogonal
complement of those differences, the cycle space. Parseval gives its energy
in a genuine orthonormal cycle basis. With isotropic transverse second
moments the difference of the relaxed energies before and after shear has
the finite-network phantom modulus. The strand covariance is an ensemble
input. No excluded-volume interaction is included.
-/

set_option autoImplicit false
open MeasureTheory
open scoped RealInnerProductSpace

namespace Coelestis.SoftMatter

variable {J E Ω : Type*} [Fintype J] [Fintype E]

/-- Endpoint differences, represented in the Euclidean strand space. -/
noncomputable def phantomEuclideanDifference (tail head : E → J) :
    (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
  (WithLp.linearEquiv 2 ℝ (E → ℝ)).symm.toLinearMap.comp
    (phantomJunctionDifference tail head)

/-- Squared strand offset after moving the junctions. -/
noncomputable def phantomJunctionCost (tail head : E → J)
    (x : EuclideanSpace ℝ E) (u : J → ℝ) : ℝ :=
  ‖x + phantomEuclideanDifference tail head u‖ ^ 2

/-- The squared norm of the cycle component of a strand offset. -/
noncomputable def phantomRelaxedCost (tail head : E → J) (x : EuclideanSpace ℝ E) : ℝ :=
  ‖(phantomEuclideanDifference tail head).rangeᗮ.starProjection x‖ ^ 2

/-- The cycle component is exactly the residual of junction energy minimization. -/
theorem phantom_junction_minimum (tail head : E → J) (x : EuclideanSpace ℝ E) :
    IsLeast (Set.range (phantomJunctionCost tail head x)) (phantomRelaxedCost tail head x) := by
  sorry

/-- The cycle dimension computed in Euclidean space equals the incidence quotient dimension. -/
theorem phantom_cycle_finrank (tail head : E → J) :
    Module.finrank ℝ (phantomEuclideanDifference tail head).rangeᗮ =
      Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range) := by
  sorry

/-- An orthonormal basis of the actual cycle space, indexed by the incidence quotient. -/
noncomputable def phantomCycleBasis (tail head : E → J) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range))) ℝ
      (phantomEuclideanDifference tail head).rangeᗮ :=
  (stdOrthonormalBasis ℝ _).reindex (finCongr (phantom_cycle_finrank tail head))

/-- The expected change of the minimized energy density under simple shear. -/
theorem phantom_relaxed_shear [DecidableEq E] [MeasurableSpace Ω]
    (tail head : E → J) (root : J)
    (connected : ∀ j, Relation.EqvGen (TubeStrandAdjacent tail head) root j)
    (f θ V b γ : ℝ) (hb : 0 < b) (hf : f ≠ 0) (hV : 0 < V)
    (hE : (Fintype.card E : ℝ) ≠ 0)
    (hdegree : f * (Fintype.card J : ℝ) = 2 * (Fintype.card E : ℝ))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : E → Ω → ℝ)
    (hxy : ∀ e j, Integrable (fun ω => X e ω * Y j ω) μ)
    (hyy : ∀ e j, Integrable (fun ω => Y e ω * Y j ω) μ)
    (hzero : ∀ e j, (∫ ω, X e ω * Y j ω ∂μ) = 0)
    (hcov : ∀ e j, (∫ ω, Y e ω * Y j ω ∂μ) = if e = j then b else 0) :
    θ / (2 * b * V) * (∫ ω,
      phantomRelaxedCost tail head (WithLp.toLp 2 (fun e => X e ω + γ * Y e ω)) -
      phantomRelaxedCost tail head (WithLp.toLp 2 (fun e => X e ω)) ∂μ) =
      (Fintype.card E : ℝ) / V * θ * (1 - 2 / f + 1 / (Fintype.card E : ℝ)) * γ ^ 2 / 2 := by
  sorry

open Filter Topology in
/-- Combining corollary (PS-12.3): for a sequence of connected f-functional networks
at fixed strand density ν (volume V = E/ν), the relaxed-junction shear modulus
G = (2/γ²) · (expected energy density change under shear γ) equals the finite-network
value ν θ (1 − 2/f + 1/E) and tends to the phantom modulus ν θ (1 − 2/f) as the
strand count E grows. -/
theorem phantom_relaxed_shear_atTop {Js Es Ωs : ℕ → Type*}
    [∀ n, Fintype (Js n)] [∀ n, Fintype (Es n)] [∀ n, DecidableEq (Es n)]
    [∀ n, MeasurableSpace (Ωs n)]
    (tail head : ∀ n, Es n → Js n) (root : ∀ n, Js n)
    (connected : ∀ n j, Relation.EqvGen (TubeStrandAdjacent (tail n) (head n)) (root n) j)
    (f θ ν b γ : ℝ) (hb : 0 < b) (hf : f ≠ 0) (hν : 0 < ν) (hγ : γ ≠ 0)
    (hE : ∀ n, (Fintype.card (Es n) : ℝ) ≠ 0)
    (hdegree : ∀ n, f * (Fintype.card (Js n) : ℝ) = 2 * (Fintype.card (Es n) : ℝ))
    (hLarge : Tendsto (fun n => (Fintype.card (Es n) : ℝ)) atTop atTop)
    (μ : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (μ n)] (X Y : ∀ n, Es n → Ωs n → ℝ)
    (hxy : ∀ n e j, Integrable (fun ω => X n e ω * Y n j ω) (μ n))
    (hyy : ∀ n e j, Integrable (fun ω => Y n e ω * Y n j ω) (μ n))
    (hzero : ∀ n e j, (∫ ω, X n e ω * Y n j ω ∂μ n) = 0)
    (hcov : ∀ n e j, (∫ ω, Y n e ω * Y n j ω ∂μ n) = if e = j then b else 0) :
    let G := fun n => 2 / γ ^ 2 * (θ / (2 * b * ((Fintype.card (Es n) : ℝ) / ν)) * (∫ ω,
      phantomRelaxedCost (tail n) (head n) (WithLp.toLp 2 (fun e => X n e ω + γ * Y n e ω)) -
      phantomRelaxedCost (tail n) (head n) (WithLp.toLp 2 (fun e => X n e ω)) ∂μ n))
    (∀ n, G n = ν * θ * (1 - 2 / f + 1 / (Fintype.card (Es n) : ℝ))) ∧
      Tendsto G atTop (𝓝 (ν * θ * (1 - 2 / f))) := by
  sorry

end Coelestis.SoftMatter
