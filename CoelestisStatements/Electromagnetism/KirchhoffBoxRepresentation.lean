import Mathlib
import CoelestisStatements.Electromagnetism.KirchhoffCutoffRepresentation

/-!
# EL-10 · Kirchhoff–Helmholtz boundary integral on a rectangular box (statement)

Surface form of the Helmholtz–Kirchhoff representation formula on `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`, Lebesgue measure). Let `G(x) = e^{ik|x|}/(4π|x|)` be the outgoing
Green function of `Δ + k²` (`kirchhoffGreen3`) and let `B = [a₁,b₁]×[a₂,b₂]×[a₃,b₃]` be a closed
rectangular box. If `u` is `C²` on `ℝ³`, solves `Δu + k²u = 0` at every point of `B`, and `x₀` lies
in the open box, then

  `u(x₀) = ∮_{∂B} (G(x - x₀) ∂ₙu(x) - u(x) ∂ₙG(x - x₀)) dS(x)`,

with `∂ₙ` the outward normal derivative. On the face `xᵢ = bᵢ` the outward normal is `+eᵢ`, on
the face `xᵢ = aᵢ` it is `-eᵢ`; each face integral is a Lebesgue integral over the remaining two
coordinates (`Fin.insertNth`), which is the surface measure of a flat face. This is Kirchhoff's
integral theorem (Kirchhoff 1883) for the box.

Setting and assumptions.
* The wavenumber `k` is real.
* `u : ℝ³ → ℂ` is `C²` on all of `ℝ³`; the Helmholtz equation is assumed only on the closed box.
* `Δ` is the coordinate Laplacian `kirchhoffLaplacian3`, `∂ᵢ` is `kirchhoffPartial3`, and the
  integrand on a face with normal `eᵢ` is `kirchhoffGreenFlux3 G u i = G ∂ᵢu - u ∂ᵢG`.
* The field point `x₀` lies strictly inside the box (`aᵢ < x₀ᵢ < bᵢ`).
* Points of `ℝ³` are written `WithLp.toLp 2 y` for coordinate vectors `y : Fin 3 → ℝ`.

Proof sketch. Choose two smooth bumps around `x₀`: `χ₁ = 1` on `B(x₀,r)`, `χ₁ = 0` off
`B(x₀,2r)`, and `χ = 1` on `B(x₀,3r)`, `χ = 0` off `B(x₀,4r)`, with `B̄(x₀,4r)` inside the open box.
The cutoff representation (`kirchhoff_cutoff_representation`) gives
`u(x₀) = -∫ G(x-x₀) S`, `S = 2∇χ·∇u + uΔχ`, and `S` vanishes off `B̄(x₀,4r)`. Put
`w = (1-χ)u` and `H = G(·-x₀)(1-χ₁)`; both are `C²` on `ℝ³` (the singularity is cut out of `H`).
On the box `S = -(Δ+k²)w`, `G(·-x₀)(Δ+k²)w = H(Δ+k²)w` (where `χ₁ ≠ 0`, `w` vanishes nearby) and
`w(Δ+k²)H = 0` (where `w ≠ 0`, `H` is the Green function off its pole). Hence
`G(·-x₀)S = wΔH - HΔw` on the box, and Green's second identity on the box
(`kirchhoff_box_green_identity`, transported from `Fin 3 → ℝ` to `ℝ³` by the volume-preserving
map `WithLp.toLp`) turns the volume integral into face fluxes. Near the faces `w = u` and
`H = G(·-x₀)`, which gives the Kirchhoff integrand.

Not covered: general (non-box) smooth domains and surface measures, Kirchhoff's aperture
boundary values (the Kirchhoff approximation) and the passage to the Fresnel/Fraunhofer kernel,
exterior domains and the Sommerfeld radiation condition, complex wavenumbers, and points `x₀` on
or outside the box (where the integral gives `u(x₀)/2`-type jumps or `0`).

Catalogue: EL-10 (draft module toward the Kirchhoff boundary integral).
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Coordinate partial derivative `∂ᵢf(x)` on `ℝ³`. -/
noncomputable def kirchhoffPartial3 (f : E3 → ℂ) (i : Fin 3) (x : E3) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Green current component `f ∂ᵢg - g ∂ᵢf`; its flux through a face with normal `eᵢ` is the
Kirchhoff integrand when `f` is the Green function and `g` the field. -/
noncomputable def kirchhoffGreenFlux3 (f g : E3 → ℂ) (i : Fin 3) (x : E3) : ℂ :=
  f x * kirchhoffPartial3 g i x - g x * kirchhoffPartial3 f i x

/-- The coordinate Laplacian only depends on the germ of the function. -/
theorem kirchhoffLaplacian3_congr {f g : E3 → ℂ} {x : E3} (hfg : f =ᶠ[𝓝 x] g) :
    kirchhoffLaplacian3 f x = kirchhoffLaplacian3 g x := by
  sorry

/-- The partial derivative only depends on the germ of the function. -/
theorem kirchhoffPartial3_congr {f g : E3 → ℂ} {x : E3} (i : Fin 3) (hfg : f =ᶠ[𝓝 x] g) :
    kirchhoffPartial3 f i x = kirchhoffPartial3 g i x := by
  sorry

/-- The Green current only depends on the germs of the two functions. -/
theorem kirchhoffGreenFlux3_congr {f f' g g' : E3 → ℂ} {x : E3} (i : Fin 3)
    (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    kirchhoffGreenFlux3 f g i x = kirchhoffGreenFlux3 f' g' i x := by
  sorry

/-- The coordinate Laplacian of a function vanishing near `x` is zero at `x`. -/
theorem kirchhoffLaplacian3_eq_zero_of_eventually {f : E3 → ℂ} {x : E3}
    (hf : f =ᶠ[𝓝 x] fun _ => (0 : ℂ)) : kirchhoffLaplacian3 f x = 0 := by
  sorry

/-- Linearity of the coordinate Laplacian on `C²` functions (difference). -/
theorem kirchhoffLaplacian3_sub (f g : E3 → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E3) :
    kirchhoffLaplacian3 (fun y => f y - g y) x =
      kirchhoffLaplacian3 f x - kirchhoffLaplacian3 g x := by
  sorry

/-- The translated Green function `G(· - x₀)` solves the Helmholtz equation off `x₀`. -/
theorem kirchhoffGreen3_shift_helmholtz (k : ℝ) (x₀ x : E3) (hx : x ≠ x₀) :
    kirchhoffLaplacian3 (fun y => kirchhoffGreen3 k (y - x₀)) x +
      (k : ℂ) ^ 2 * kirchhoffGreen3 k (x - x₀) = 0 := by
  sorry

/-- The Green function is `C²` away from its pole. -/
theorem contDiffAt_kirchhoffGreen3 (k : ℝ) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (kirchhoffGreen3 k) y := by
  sorry

/-- **Green's second identity on a box in `ℝ³`.** For `C²` fields `w, g` on `ℝ³` and a box
`[a, b]` in coordinates, `∫_B (wΔg - gΔw) = Σᵢ (∫_{xᵢ=bᵢ} - ∫_{xᵢ=aᵢ}) (w∂ᵢg - g∂ᵢw)`. -/
theorem kirchhoff_box_green_identity_euclidean (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (w g : E3 → ℂ) (hw : ContDiff ℝ 2 w) (hg : ContDiff ℝ 2 g) :
    (∫ y in Icc a b, (w (WithLp.toLp 2 y) * kirchhoffLaplacian3 g (WithLp.toLp 2 y) -
        g (WithLp.toLp 2 y) * kirchhoffLaplacian3 w (WithLp.toLp 2 y))) =
      ∑ i : Fin 3,
        ((∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            kirchhoffGreenFlux3 w g i (WithLp.toLp 2 (Fin.insertNth i (b i) z))) -
         ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            kirchhoffGreenFlux3 w g i (WithLp.toLp 2 (Fin.insertNth i (a i) z))) := by
  sorry

/-- **Kirchhoff's integral theorem on a box.** If `u` is `C²` on `ℝ³` and solves
`Δu + k²u = 0` on the closed box `[a, b]`, then for every `x₀` in the open box
`u(x₀) = Σᵢ (∫_{xᵢ=bᵢ} - ∫_{xᵢ=aᵢ}) (G(x - x₀) ∂ᵢu(x) - u(x) ∂ᵢG(x - x₀))`, i.e.
`u(x₀) = ∮ (G ∂ₙu - u ∂ₙG) dS` with the outgoing Green function `G = e^{ikr}/(4πr)`. -/
theorem kirchhoff_box_representation (k : ℝ) (u : E3 → ℂ) (x₀ : E3) (a b : Fin 3 → ℝ)
    (hu : ContDiff ℝ 2 u) (hInside : ∀ i, a i < x₀ i ∧ x₀ i < b i)
    (hHelmholtz : ∀ x : E3, (∀ i, x i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u x + (k : ℂ) ^ 2 * u x = 0) :
    u x₀ = ∑ i : Fin 3,
      ((∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - x₀)) u i
            (WithLp.toLp 2 (Fin.insertNth i (b i) z))) -
       ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - x₀)) u i
            (WithLp.toLp 2 (Fin.insertNth i (a i) z))) := by
  sorry

end Coelestis.Electromagnetism
