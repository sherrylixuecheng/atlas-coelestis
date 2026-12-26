import CoelestisStatements.Electromagnetism.ElectrostaticUniqueness
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Order.Fin.Tuple

/-!
# EL-18 · Green's first identity and electrostatic uniqueness on a box

Theory: uniqueness of the electrostatic boundary-value problem. Two C² potentials with the
same Laplacian in a domain and the same Dirichlet data (or the same normal derivatives) on its
boundary agree (or differ by a constant). The classical proof uses Green's first identity
`∫_Ω (|∇w|² + w Δw) = ∮_{∂Ω} w ∂_n w`, which EL-18.1–EL-18.2 take as the hypothesis `hGreen`.

Setting and assumptions: three-space in coordinates `Fin 3 → ℝ`; the domain is the box with
`a i < b i`. `u, v` are C² on all of three-space, with equal coordinate Laplacians
`Σᵢ ∂ᵢ∂ᵢ` in the open box. Dirichlet: `u = v` on every face. Neumann: `∂ᵢu = ∂ᵢv` on the two
faces normal to `eᵢ`, so the outward normal derivatives agree.

Version: here Green's first identity is proved on the box from Mathlib's divergence theorem
(`integral_divergence_of_hasFDerivAt_off_countable'`) applied to the field `w ∂ᵢw`; the face
terms carry the outward normals `±eᵢ` and the face Lebesgue measure. No `hGreen` or
energy-integrability hypothesis remains.

Proof sketch: the divergence of `w ∇w` is `|∇w|² + w Δw`. The boundary pairing vanishes under
either boundary condition; the source term vanishes because `Δw = 0` on the closed box by
continuity. Then `∫ |∇w|² = 0`, so `∇w = 0` on the open box, `w` is constant there and, by
continuity, on the closed box.

Not covered: general domains (Mathlib has no divergence theorem for smooth boundaries), the
link of `Σᵢ ∂ᵢ∂ᵢ` to the Euclidean-space Laplacian of EL-18.1, unbounded domains, and the image
problems of EL-18.3–EL-18.4.

Catalogue id: EL-18 (proposed EL-18.5–EL-18.7). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace Coelestis.Electromagnetism

/-- Partial derivative along the `i`-th coordinate of `Fin 3 → ℝ`. -/
def boxPartial (w : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ w x (Pi.single i 1)

/-- Coordinate Laplacian `Σᵢ ∂ᵢ∂ᵢ w`. -/
def boxLaplacian (w : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, boxPartial (boxPartial w i) i x

/-- Boundary term of Green's first identity on the box `[a, b]`: for each `i`, the integral of
`w ∂ᵢw` over the face `xᵢ = bᵢ` (outward normal `eᵢ`) minus that over `xᵢ = aᵢ` (outward
normal `-eᵢ`), with Lebesgue measure on the face. -/
def boxBoundaryPairing (a b : Fin 3 → ℝ) (w : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        w (Fin.insertNth (α := fun _ => ℝ) i (b i) y) *
          boxPartial w i (Fin.insertNth (α := fun _ => ℝ) i (b i) y)) -
      ∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        w (Fin.insertNth (α := fun _ => ℝ) i (a i) y) *
          boxPartial w i (Fin.insertNth (α := fun _ => ℝ) i (a i) y))

/-- Green's first identity on a box, derived from the divergence theorem. -/
theorem box_green_first_identity (a b : Fin 3 → ℝ) (hab : a ≤ b) (w : (Fin 3 → ℝ) → ℝ)
    (hw : ContDiff ℝ 2 w) :
    (∫ x in Icc a b, ∑ i, boxPartial w i x ^ 2) + (∫ x in Icc a b, w x * boxLaplacian w x) =
      boxBoundaryPairing a b w := by
  sorry

/-- Dirichlet uniqueness on a box: equal Laplacians inside and equal values on the faces give
equal potentials on the closed box. Green's identity is derived, not assumed. -/
theorem box_dirichlet_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (u v : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (boxLaplacian u) (boxLaplacian v) (pi univ fun i => Ioo (a i) (b i)))
    (hData : ∀ x ∈ Icc a b, (∃ i, x i = a i ∨ x i = b i) → u x = v x) :
    EqOn u v (Icc a b) := by
  sorry

/-- Neumann uniqueness on a box: equal Laplacians inside and equal outward normal derivatives
on the faces give potentials that differ by a constant on the closed box. -/
theorem box_neumann_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (u v : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (boxLaplacian u) (boxLaplacian v) (pi univ fun i => Ioo (a i) (b i)))
    (hData : ∀ x ∈ Icc a b, ∀ i, (x i = a i ∨ x i = b i) →
      boxPartial u i x = boxPartial v i x) :
    ∃ c : ℝ, EqOn (u - v) (fun _ => c) (Icc a b) := by
  sorry

end Coelestis.Electromagnetism
