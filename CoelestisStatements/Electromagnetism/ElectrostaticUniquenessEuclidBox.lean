import CoelestisStatements.Electromagnetism.ElectrostaticUniquenessBox
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# EL-18 · Green's first identity for a box in Euclidean three-space

Theory: uniqueness of the electrostatic boundary-value problem. EL-18.1–EL-18.2
(`electrostatic_dirichlet_unique`, `electrostatic_neumann_unique`) take Green's first identity
`∫_Ω (‖∇w‖² + w Δw) = ∮_{∂Ω} w ∂_n w dσ` as the hypothesis `hGreen`, with the surface measure `σ`
and the outward normal supplied by the caller, and the finite field energy as `hEnergy`.
This file discharges both hypotheses when `Ω` is an open rectangular box in
`EuclideanSpace ℝ (Fin 3)`, with Mathlib's Euclidean Laplacian `Δ` and operator norm of the
derivative, exactly in the form EL-18.1–EL-18.2 use.

Setting: `a i < b i` for every coordinate; `Ω = {x | ∀ i, a i < x i < b i}`. The surface measure
`boxSurfaceMeasure a b` is the sum over the six faces of the push-forward of two-dimensional
Lebesgue measure on the open face; this is the area measure of the box surface (edges and corners
carry no area). The outward normal `boxOuterNormal a b` is `±eᵢ` on the open face `xᵢ = bᵢ`
(resp. `xᵢ = aᵢ`); on edges and corners, a set of zero area, it is the sum of the adjacent face
normals. The potential is C² on all of three-space.

Proof sketch: pull `w` back to `Fin 3 → ℝ`; the Euclidean norm of the derivative becomes
`Σᵢ (∂ᵢw)²` (Riesz representation in the standard orthonormal basis) and `Δ` becomes
`Σᵢ ∂ᵢ∂ᵢ` (Mathlib's orthonormal-basis formula for the Laplacian). The volume integrals transfer
because `toLp` preserves volume; the surface integral splits over the six faces, on each of which
the normal is constant. The identity is then EL-18.5, `box_green_first_identity`, proved from
Mathlib's divergence theorem on a box.

Results: `euclidBox_green_first_identity` (the hypothesis `hGreen` of EL-18.1–EL-18.2 holds for
every C² potential), and `euclidBox_dirichlet_unique`, `euclidBox_neumann_unique`: EL-18.1 and
EL-18.2 on a box with no Green-identity and no energy hypothesis.

Not covered: domains other than boxes (Mathlib has no divergence theorem on bounded C¹ domains at
this pin; the same gap blocks EL-02, see the R-EL02 plan), unbounded domains with decay at
infinity, and hence uniqueness for the plane and sphere image problems EL-18.3–EL-18.4.

Catalogue id: EL-18 (proposed EL-18.8–EL-18.10). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The open box `{x | ∀ i, a i < x i < b i}` in Euclidean three-space. -/
def euclidOpenBox (a b : Fin 3 → ℝ) : Set 𝔼 :=
  {x | ∀ i, a i < x i ∧ x i < b i}

/-- The open rectangle `Π_{j ≠ i} (a j, b j)` parametrising the two faces normal to `eᵢ`. -/
def boxFaceRect (a b : Fin 3 → ℝ) (i : Fin 3) : Set (Fin 2 → ℝ) :=
  pi univ fun j => Ioo (a (i.succAbove j)) (b (i.succAbove j))

/-- The face point with `i`-th coordinate `c` and remaining coordinates `y`. -/
def boxFaceEmbed (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ) : 𝔼 :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i c y)

/-- Area measure on the surface of the box: two-dimensional Lebesgue measure on each open face,
pushed forward to Euclidean three-space and summed over the six faces. -/
def boxSurfaceMeasure (a b : Fin 3 → ℝ) : Measure 𝔼 :=
  ∑ i : Fin 3, (Measure.map (boxFaceEmbed i (b i)) (volume.restrict (boxFaceRect a b i)) +
    Measure.map (boxFaceEmbed i (a i)) (volume.restrict (boxFaceRect a b i)))

/-- The `i`-th component of the outward normal: `1` on `xᵢ = bᵢ`, `-1` on `xᵢ = aᵢ`, else `0`. -/
def boxNormalCoeff (a b : Fin 3 → ℝ) (i : Fin 3) (x : 𝔼) : ℝ :=
  if x i = b i then 1 else if x i = a i then -1 else 0

/-- Outward unit normal of the box on its open faces (on edges and corners, a set of zero area,
the sum of the adjacent face normals). -/
def boxOuterNormal (a b : Fin 3 → ℝ) (x : 𝔼) : 𝔼 :=
  ∑ i, boxNormalCoeff a b i x • EuclideanSpace.single i 1

/-! ### Results -/

/-- Green's first identity on a box in Euclidean three-space: the hypothesis `hGreen` of
EL-18.1–EL-18.2 holds for every C² potential, with the box's area measure and outward normal. -/
theorem euclidBox_green_first_identity (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (w : 𝔼 → ℝ) (hw : ContDiff ℝ 2 w) :
    electrostaticGreenIdentity (euclidOpenBox a b) (boxSurfaceMeasure a b)
      (boxOuterNormal a b) w := by
  sorry

/-- EL-18.1 on a box: equal Laplacians inside and equal values on the boundary give equal
potentials on the closed box. No Green-identity or energy hypothesis remains. -/
theorem euclidBox_dirichlet_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    {u v : 𝔼 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (Δ u) (Δ v) (euclidOpenBox a b))
    (hData : EqOn u v (frontier (euclidOpenBox a b))) :
    EqOn u v (closure (euclidOpenBox a b)) := by
  sorry

/-- EL-18.2 on a box: equal Laplacians inside and equal outward normal derivatives on the
boundary give potentials differing by a constant on the closed box. No Green-identity or energy
hypothesis remains. -/
theorem euclidBox_neumann_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    {u v : 𝔼 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (Δ u) (Δ v) (euclidOpenBox a b))
    (hData : ∀ x ∈ frontier (euclidOpenBox a b),
      fderiv ℝ u x (boxOuterNormal a b x) = fderiv ℝ v x (boxOuterNormal a b x)) :
    ∃ c : ℝ, EqOn (u - v) (fun _ => c) (closure (euclidOpenBox a b)) := by
  sorry

end Coelestis.Electromagnetism
