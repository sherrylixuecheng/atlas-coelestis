import CoelestisStatements.SolidElectronic.WannierSeamWinding
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# BS-15 · Gluing a three-dimensional rank-one Bloch slab

A periodic seam on the two remaining angular axes lifts through the
circle covering to a real phase on `ℝ²`. The changes of the lifted phase
over the two lattice translations are the basic circle windings. They
vanish exactly when the lift is periodic. This gives the seam correction
for a normalized rank-one slab section, and the two transverse
projector fluxes determine the windings by restriction to coordinate planes.

The section on the slab is an input. Constructing it from a three-dimensional
projector and the remaining face flux is a separate step. For the
matching-matrix approach to three-dimensional Wannier frames see Cornean
and Monaco, https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate unitInterval

namespace Coelestis.SolidElectronic

/-- A continuous doubly periodic seam has a doubly periodic real phase
exactly when the two coordinate loops through the origin have zero winding. -/
theorem wannier_torus_seam_periodic_phase_iff (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hUnit : ∀ p, ‖g p‖ = 1)
    (hY : ∀ z, Function.Periodic (fun y => g (y, z)) 1)
    (hZ : ∀ y, Function.Periodic (fun z => g (y, z)) 1) :
    (wannierSeamWinding (fun y => g (y, 0)) (hg.comp (continuous_id.prodMk continuous_const))
        (fun y => hUnit (y, 0)) (hY 0).eq = 0 ∧
      wannierSeamWinding (fun z => g (0, z)) (hg.comp (continuous_const.prodMk continuous_id))
        (fun z => hUnit (0, z)) (hZ 0).eq = 0) ↔
    ∃ θ : C(ℝ × ℝ, ℝ),
      (∀ p, Complex.exp ((θ p : ℂ) * Complex.I) = g p) ∧
      (∀ z, Function.Periodic (fun y => θ (y, z)) 1) ∧
      (∀ y, Function.Periodic (fun z => θ (y, z)) 1) := by
  sorry

/-- The two transverse flux conditions glue a normalized rank-one slab
section to a continuous unit section on the three-torus. -/
theorem wannier_rank_one_slab_glue_of_transverse_flux_zero {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (u : ι → ℝ × (ℝ × ℝ) → ℂ)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hPer : ∀ y z, Q (1, y, z) = Q (0, y, z))
    (hDiffY : ∀ i j, Differentiable ℝ (fun p : ℝ × ℝ => Q (p.1, p.2, 0) i j))
    (hDiffZ : ∀ i j, Differentiable ℝ (fun p : ℝ × ℝ => Q (p.1, 0, p.2) i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hNorm : ∀ p, ∑ i, conj (u i p) * u i p = 1)
    (hUY : ∀ i x z, Function.Periodic (fun y => u i (x, y, z)) 1)
    (hUZ : ∀ i x y, Function.Periodic (fun z => u i (x, y, z)) 1)
    (hFixed : ∀ p, p.1 ∈ Icc (0 : ℝ) 1 → Q p *ᵥ (fun i => u i p) = fun i => u i p)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
        (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w := by
  sorry

end Coelestis.SolidElectronic
