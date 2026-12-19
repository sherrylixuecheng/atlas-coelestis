import Coelestis.SoftMatter.PhantomProjectedShear
import Coelestis.SoftMatter.PhantomRubberModes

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
  let D := phantomEuclideanDifference tail head
  let R := D.range
  have hd (v : J → ℝ) : Rᗮ.starProjection (x + D v) = Rᗮ.starProjection x := by
    rw [map_add, R.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self D v),
      add_zero]
  change IsLeast (Set.range (fun v => ‖x + D v‖ ^ 2)) (‖Rᗮ.starProjection x‖ ^ 2)
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := (show -R.starProjection x ∈ D.range from
      R.neg_mem (R.orthogonalProjectionOnto x).property)
    refine ⟨v, ?_⟩
    change ‖x + D v‖ ^ 2 = ‖Rᗮ.starProjection x‖ ^ 2
    rw [hv, ← sub_eq_add_neg]
    rw [← Submodule.starProjection_orthogonal_val (K := R) x]
  · rintro _ ⟨v, rfl⟩
    change ‖Rᗮ.starProjection x‖ ^ 2 ≤ ‖x + D v‖ ^ 2
    rw [R.norm_sq_eq_add_norm_sq_starProjection (x + D v), hd v]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The cycle dimension computed in Euclidean space equals the incidence quotient dimension. -/
theorem phantom_cycle_finrank (tail head : E → J) :
    Module.finrank ℝ (phantomEuclideanDifference tail head).rangeᗮ =
      Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range) := by
  let d := phantomJunctionDifference tail head
  let e := (WithLp.linearEquiv 2 ℝ (E → ℝ)).symm
  let R := (phantomEuclideanDifference tail head).range
  have hR : R = d.range.map e.toLinearMap := LinearMap.range_comp _ _
  have hr := e.finrank_map_eq d.range
  have hdim := e.finrank_eq
  change Module.finrank ℝ (E → ℝ) = Module.finrank ℝ (EuclideanSpace ℝ E) at hdim
  have horth := R.finrank_add_finrank_orthogonal
  have hquot := d.range.finrank_quotient_add_finrank
  rw [← hR] at hr
  change Module.finrank ℝ Rᗮ = Module.finrank ℝ ((E → ℝ) ⧸ d.range)
  refine Nat.add_left_cancel (show Module.finrank ℝ R + Module.finrank ℝ Rᗮ =
    Module.finrank ℝ R + Module.finrank ℝ ((E → ℝ) ⧸ d.range) from ?_)
  calc
    Module.finrank ℝ R + Module.finrank ℝ Rᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ E) := horth
    _ = Module.finrank ℝ (E → ℝ) := hdim.symm
    _ = Module.finrank ℝ ((E → ℝ) ⧸ d.range) + Module.finrank ℝ d.range := hquot.symm
    _ = Module.finrank ℝ R + Module.finrank ℝ ((E → ℝ) ⧸ d.range) := by rw [hr, add_comm]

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
  let B := phantomCycleBasis tail head
  let u := fun k e => (B k : EuclideanSpace ℝ E) e
  have hu (k) : ∑ e, u k e ^ 2 = 1 := by
    change (∑ e, (B k : EuclideanSpace ℝ E) e ^ 2) = 1
    rw [← EuclideanSpace.real_norm_sq_eq (B k : EuclideanSpace ℝ E)]
    change ‖B k‖ ^ 2 = 1
    rw [B.orthonormal.norm_eq_one k, one_pow]
  have hParseval (x : EuclideanSpace ℝ E) :
      phantomRelaxedCost tail head x =
        ∑ k, (∑ e, u k e * x e) ^ 2 := by
    unfold phantomRelaxedCost
    rw [Submodule.starProjection_apply]
    change ‖(phantomEuclideanDifference tail head).rangeᗮ.orthogonalProjectionOnto x‖ ^ 2 = _
    rw [← B.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.conj_to_real, mul_comm, u]
  have hShear (ω : Ω) :
      phantomRelaxedCost tail head (WithLp.toLp 2 (fun e => X e ω + γ * Y e ω)) -
      phantomRelaxedCost tail head (WithLp.toLp 2 (fun e => X e ω)) =
        ∑ k, ((rubberMode (u k) X ω + γ * rubberMode (u k) Y ω) ^ 2 -
          rubberMode (u k) X ω ^ 2) := by
    rw [hParseval, hParseval, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hlin : (∑ e, u k e * (X e ω + γ * Y e ω)) =
        rubberMode (u k) X ω + γ * rubberMode (u k) Y ω := by
      unfold rubberMode
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simpa only [WithLp.ofLp_toLp, rubberMode] using
      congrArg (fun t : ℝ => t ^ 2 - rubberMode (u k) X ω ^ 2) hlin
  have hi (k) : Integrable (fun ω =>
      (rubberMode (u k) X ω + γ * rubberMode (u k) Y ω) ^ 2 -
        rubberMode (u k) X ω ^ 2) μ := by
    have hx := (rubber_mode_moment μ (u k) (hu k) X Y 0 hxy
      (fun e j => by simp [hzero])).1
    have hy := (rubber_mode_moment μ (u k) (hu k) Y Y b hyy hcov).1
    convert (hx.const_mul (2 * γ)).add (hy.const_mul (γ ^ 2)) using 1
    ext ω
    simp only [Pi.add_apply]
    ring
  simp_rw [hShear]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  exact phantom_projected_shear tail head root connected f θ V b γ hb hf hV hE
    hdegree μ X Y hxy hyy hzero hcov u hu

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
  intro G
  have hV (n : ℕ) : 0 < (Fintype.card (Es n) : ℝ) / ν :=
    div_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (hE n).symm) hν
  have hrank (n : ℕ) : G n = θ * (Module.finrank ℝ ((Es n → ℝ) ⧸
      (phantomJunctionDifference (tail n) (head n)).range) : ℝ) /
        ((Fintype.card (Es n) : ℝ) / ν) := by
    have hshear := phantom_relaxed_shear (tail n) (head n) (root n) (connected n) f θ
      ((Fintype.card (Es n) : ℝ) / ν) b γ hb hf (hV n) (hE n) (hdegree n) (μ n) (X n) (Y n)
      (hxy n) (hyy n) (hzero n) (hcov n)
    have hfin := phantomShearModulus_finite (tail n) (head n) (root n) (connected n) f θ
      ((Fintype.card (Es n) : ℝ) / ν) hf (hV n).ne' (hE n) (hdegree n)
    simp only [G]
    rw [hshear, hfin]
    field_simp
  refine ⟨fun n => ?_, ?_⟩
  · rw [hrank n, phantomShearModulus_finite (tail n) (head n) (root n) (connected n) f θ
      ((Fintype.card (Es n) : ℝ) / ν) hf (hV n).ne' (hE n) (hdegree n)]
    field_simp [hE n, hν.ne']
  · exact (phantomShearModulus_atTop tail head root connected f θ ν hf hν.ne' hE hdegree
      hLarge).congr (fun n => (hrank n).symm)

end Coelestis.SoftMatter
