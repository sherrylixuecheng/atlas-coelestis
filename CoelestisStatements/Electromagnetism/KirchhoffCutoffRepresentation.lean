import Mathlib

/-!
# EL-10 · Kirchhoff–Helmholtz representation formula with a smooth cutoff (statement)

Volume (cutoff) form of the Helmholtz–Kirchhoff representation formula on `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`, Lebesgue measure `volume`). Let `G(x) = e^{ik|x|}/(4π|x|)` be the
outgoing Green function of `Δ + k²`. If `u` solves `Δu + k²u = 0` on the topological support of a
cutoff `χ`, then

  `χ(x₀) u(x₀) = -∫ G(x - x₀) (2 ∇χ(x)·∇u(x) + u(x) Δχ(x)) dx`,

and in particular `u(x₀) = -∫ G(x - x₀) (2 ∇χ·∇u + u Δχ) dx` when `χ = 1` near `x₀`. In that
case the integrand vanishes on a neighbourhood of `x₀`, so the kernel is only evaluated away from
its singularity: the value of `u` at `x₀` is recovered from `u` and `∇u` on the transition layer
of the cutoff. Letting the layer shrink to a surface gives the boundary (Kirchhoff) integral; that
limit is not part of this file.

Setting and assumptions.
* The wavenumber `k` is real.
* `u : ℝ³ → ℂ` is `C²` on all of `ℝ³`; the Helmholtz equation is assumed only at the points of
  `tsupport χ`.
* The cutoff `χ : ℝ³ → ℂ` is `C²` with compact support. A real cutoff is covered by composing
  with the coercion `ℝ → ℂ`.
* `Δ` is the coordinate Laplacian `kirchhoffLaplacian3` (sum of the three second partial
  derivatives along `EuclideanSpace.single i 1`) and `∇χ·∇u` is `kirchhoffGradDot3`, the sum of
  products of the coordinate partial derivatives (no complex conjugation).
* `G 0 = 0` by Lean's division convention; this point has measure zero.

Not covered: the surface (boundary) form of the Kirchhoff integral on a domain, the limit of
cutoffs tending to an indicator function, the Sommerfeld radiation condition and exterior
problems, Kirchhoff's aperture boundary values, and complex wavenumbers.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Coordinate Laplacian on `ℝ³`: the sum of the three second partial derivatives. -/
noncomputable def kirchhoffLaplacian3 (f : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
    (EuclideanSpace.single i (1 : ℝ))

/-- The outgoing Green function `e^{ik|x|} / (4π|x|)` of `Δ + k²` on `ℝ³`. -/
noncomputable def kirchhoffGreen3 (k : ℝ) (x : E3) : ℂ :=
  Complex.exp (Complex.I * k * ‖x‖) / (4 * π * ‖x‖)

/-- Bilinear gradient pairing `∇f·∇g = Σᵢ ∂ᵢf ∂ᵢg` (no complex conjugation). -/
noncomputable def kirchhoffGradDot3 (f g : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
    fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))

/-- Product rule for the Laplacian: `Δ(χu) = χΔu + 2∇χ·∇u + uΔχ` for `C²` functions. -/
theorem kirchhoffLaplacian3_mul (χ u : E3 → ℂ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u)
    (x : E3) :
    kirchhoffLaplacian3 (fun y => χ y * u y) x =
      χ x * kirchhoffLaplacian3 u x + 2 * kirchhoffGradDot3 χ u x +
        u x * kirchhoffLaplacian3 χ x := by
  sorry

/-- The coordinate Laplacian commutes with translations. -/
theorem kirchhoffLaplacian3_comp_add_left (f : E3 → ℂ) (a x : E3) :
    kirchhoffLaplacian3 (fun y => f (a + y)) x = kirchhoffLaplacian3 f (a + x) := by
  sorry

/-- **Cutoff representation formula, general form.** If `u` solves the Helmholtz equation on the
support of a compactly supported `C²` cutoff `χ`, then
`χ(x₀) u(x₀) = -∫ G(x - x₀) (2∇χ·∇u + uΔχ)`. -/
theorem kirchhoff_cutoff_representation_general (k : ℝ) (u χ : E3 → ℂ) (x₀ : E3)
    (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hχSupport : HasCompactSupport χ)
    (hHelmholtz : ∀ x ∈ tsupport χ, kirchhoffLaplacian3 u x + (k : ℂ) ^ 2 * u x = 0) :
    χ x₀ * u x₀ = -∫ x, kirchhoffGreen3 k (x - x₀) *
      (2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x) := by
  sorry

/-- **Kirchhoff–Helmholtz cutoff representation formula.** If `u` solves the Helmholtz equation
on the support of a compactly supported `C²` cutoff `χ` that equals `1` near `x₀`, then
`u(x₀) = -∫ G(x - x₀) (2∇χ·∇u + uΔχ)`. -/
theorem kirchhoff_cutoff_representation (k : ℝ) (u χ : E3 → ℂ) (x₀ : E3)
    (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hχSupport : HasCompactSupport χ)
    (hHelmholtz : ∀ x ∈ tsupport χ, kirchhoffLaplacian3 u x + (k : ℂ) ^ 2 * u x = 0)
    (hOneNear : ∀ᶠ x in 𝓝 x₀, χ x = 1) :
    u x₀ = -∫ x, kirchhoffGreen3 k (x - x₀) *
      (2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x) := by
  sorry

/-- Where the cutoff is locally constant equal to `1`, the integrand of the representation
formula vanishes: the kernel is never evaluated near its singularity. -/
theorem kirchhoff_cutoff_integrand_eventually_zero (u χ : E3 → ℂ) (x₀ : E3)
    (hOneNear : ∀ᶠ x in 𝓝 x₀, χ x = 1) :
    ∀ᶠ x in 𝓝 x₀, 2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x = 0 := by
  sorry

end Coelestis.Electromagnetism
