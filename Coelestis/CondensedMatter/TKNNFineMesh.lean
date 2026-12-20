import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-12 · Nonvanishing FHS links on sufficiently fine meshes

Take an occupied-subspace projector field on a compact metric space (in particular,
a Brillouin torus equipped with its periodic metric). At the finite mesh sites,
supply orthonormal frames inducing the sampled projectors. Continuity is imposed
on the projector field in the Euclidean operator norm. The frame choices can vary
independently from site to site.

An overlap with a nontrivial kernel would produce a nonzero vector fixed by the
difference of the two frame projectors, forcing its operator norm to be at least
one. Uniform continuity then gives a single edge-length bound guaranteeing nonzero
links in both lattice directions. CD-54 gives grid Hall quantization with its
existing orientation and normalization.

The curvature limit of the plaquette phases, the Chern number of the continuum
Bloch bundle, and the identification with Kubo response require further results.
Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix QM.Finite
open scoped Matrix.Norms.L2Operator

namespace Coelestis.CondensedMatter

variable {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]

/-- A target orthonormal frame has invertible overlap when the difference of
the frame operators has Euclidean operator norm below one. -/
theorem frameOverlap_det_ne_zero_of_opNorm_sub_lt_one (u v : Matrix a n ℂ)
    (hOrthoV : vᴴ * v = 1)
    (hClose : ‖v * vᴴ - u * uᴴ‖ < 1) :
    (uᴴ * v).det ≠ 0 := by
  intro hDet
  obtain ⟨coeff, hCoeff, hKernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  have hNonzero : v *ᵥ coeff ≠ 0 := by
    intro hZero
    apply hCoeff
    calc
      coeff = vᴴ *ᵥ (v *ᵥ coeff) := by rw [mulVec_mulVec, hOrthoV, one_mulVec]
      _ = 0 := by rw [hZero, mulVec_zero]
  have hFixed : (v * vᴴ - u * uᴴ) *ᵥ (v *ᵥ coeff) = v *ᵥ coeff := by
    rw [sub_mulVec, ← mulVec_mulVec _ v vᴴ, mulVec_mulVec _ vᴴ v, hOrthoV,
      one_mulVec, ← mulVec_mulVec _ u uᴴ, mulVec_mulVec _ uᴴ v, hKernel, mulVec_zero,
      sub_zero]
  let w : EuclideanSpace ℂ a := (EuclideanSpace.equiv a ℂ).symm (v *ᵥ coeff)
  have hNorm : 0 < ‖w‖ := norm_pos_iff.mpr (fun hZero => hNonzero (by
    simpa [w] using congrArg (EuclideanSpace.equiv a ℂ) hZero))
  have hApplied : (EuclideanSpace.equiv a ℂ).symm
      ((v * vᴴ - u * uᴴ) *ᵥ w) = w := by
    change (EuclideanSpace.equiv a ℂ).symm
      ((v * vᴴ - u * uᴴ) *ᵥ (v *ᵥ coeff)) = (EuclideanSpace.equiv a ℂ).symm (v *ᵥ coeff)
    rw [hFixed]
  have hBound := (v * vᴴ - u * uᴴ).l2_opNorm_mulVec w
  rw [hApplied] at hBound
  exact (not_lt_of_ge hBound) (by simpa using mul_lt_mul_of_pos_right hClose hNorm)

/-- Continuous occupied projectors on a compact base give a uniform mesh radius
for which all links are nonzero and the CD-54 grid conductance is quantized.
The distance is measured on the compact base, including across periodic seams. -/
theorem exists_meshRadius_gridHallConductance_quantized
    {X K : Type*} [MetricSpace X] [CompactSpace X] [AddCommGroup K] [Fintype K]
    (P : X → Matrix a a ℂ) (hContinuous : Continuous P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (sample : K → X) (u : K → Matrix a n ℂ) (x y : K) (e h : ℝ),
        (∀ k, (u k)ᴴ * u k = 1) →
        (∀ k, u k * (u k)ᴴ = P (sample k)) →
        (∀ k, dist (sample (k + x)) (sample k) < δ) →
        (∀ k, dist (sample (k + y)) (sample k) < δ) →
        (∀ k, overlapLink u x k ≠ 0) ∧
          (∀ k, overlapLink u y k ≠ 0) ∧
          ∃ m : ℤ, gridHallConductance e h u x y = e ^ 2 / h * m ∧
            latticeChernNumber u x y = m := by
  have hUniform := CompactSpace.uniformContinuous_of_continuous hContinuous
  obtain ⟨δ, hδ, hRadius⟩ := Metric.uniformContinuous_iff.mp hUniform 1 zero_lt_one
  refine ⟨δ, hδ, ?_⟩
  intro sample u x y e h hOrtho hProjector hEdgeX hEdgeY
  have hLink (step k : K) (hEdge : dist (sample (k + step)) (sample k) < δ) :
      overlapLink u step k ≠ 0 := by
    unfold overlapLink
    apply frameOverlap_det_ne_zero_of_opNorm_sub_lt_one _ _ (hOrtho (k + step))
    rw [hProjector (k + step), hProjector k, ← dist_eq_norm]
    exact hRadius hEdge
  have hx : ∀ k, overlapLink u x k ≠ 0 := fun k => hLink x k (hEdgeX k)
  have hy : ∀ k, overlapLink u y k ≠ 0 := fun k => hLink y k (hEdgeY k)
  exact ⟨hx, hy, gridHallConductance_quantized e h u x y hx hy⟩

end Coelestis.CondensedMatter
