import Mathlib
import Coelestis.Electromagnetism.HelmholtzFundamentalSolution

/-!
# EL-10 · Kirchhoff–Helmholtz representation formula with a smooth cutoff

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

Proof sketch. Apply the fundamental-solution identity of EL-57
(`helmholtzGreen3_fundamental_solution`) to the test function `φ(y) = χ(x₀+y) u(x₀+y)`. The
Laplacian commutes with translation, the product rule gives
`Δ(χu) + k²χu = χ(Δu + k²u) + 2∇χ·∇u + uΔχ`, and the first term vanishes everywhere because
`χ = 0` off `tsupport χ`. Translation invariance of Lebesgue measure moves the kernel to
`G(x - x₀)`.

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
  have hdχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hDχ : ∀ v : E3, Differentiable ℝ (fun y => fderiv ℝ χ y v) := fun v =>
    ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  have hDu : ∀ v : E3, Differentiable ℝ (fun y => fderiv ℝ u y v) := fun v =>
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  have hfirst : ∀ v : E3, (fun y => fderiv ℝ (fun y => χ y * u y) y v) =
      fun y => χ y * fderiv ℝ u y v + u y * fderiv ℝ χ y v := by
    intro v; funext y
    rw [fderiv_fun_mul (hdχ y) (hdu y)]
    simp
  have hsecond : ∀ v : E3,
      fderiv ℝ (fun y => fderiv ℝ (fun y => χ y * u y) y v) x v =
        χ x * fderiv ℝ (fun y => fderiv ℝ u y v) x v + fderiv ℝ u x v * fderiv ℝ χ x v +
          (u x * fderiv ℝ (fun y => fderiv ℝ χ y v) x v + fderiv ℝ χ x v * fderiv ℝ u x v) := by
    intro v
    have hM : HasFDerivAt (fun y => χ y * fderiv ℝ u y v + u y * fderiv ℝ χ y v) _ x :=
      ((hdχ x).hasFDerivAt.mul (hDu v x).hasFDerivAt).add
        ((hdu x).hasFDerivAt.mul (hDχ v x).hasFDerivAt)
    rw [hfirst v, hM.fderiv]
    simp
  unfold kirchhoffLaplacian3 kirchhoffGradDot3
  simp only [hsecond, Fin.sum_univ_three]
  ring

/-- The coordinate Laplacian commutes with translations. -/
theorem kirchhoffLaplacian3_comp_add_left (f : E3 → ℂ) (a x : E3) :
    kirchhoffLaplacian3 (fun y => f (a + y)) x = kirchhoffLaplacian3 f (a + x) := by
  unfold kirchhoffLaplacian3
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ (fun y => f (a + y)) y (EuclideanSpace.single i (1 : ℝ))) =
      fun y => (fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) (a + y) := by
    funext y
    rw [fderiv_comp_add_left]
  rw [h1]
  exact congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ)))
    (fderiv_comp_add_left (𝕜 := ℝ) (x := x)
      (f := fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) a)

/-- **Cutoff representation formula, general form.** If `u` solves the Helmholtz equation on the
support of a compactly supported `C²` cutoff `χ`, then
`χ(x₀) u(x₀) = -∫ G(x - x₀) (2∇χ·∇u + uΔχ)`. -/
theorem kirchhoff_cutoff_representation_general (k : ℝ) (u χ : E3 → ℂ) (x₀ : E3)
    (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hχSupport : HasCompactSupport χ)
    (hHelmholtz : ∀ x ∈ tsupport χ, kirchhoffLaplacian3 u x + (k : ℂ) ^ 2 * u x = 0) :
    χ x₀ * u x₀ = -∫ x, kirchhoffGreen3 k (x - x₀) *
      (2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x) := by
  have hΔ : ∀ f : E3 → ℂ, kirchhoffLaplacian3 f = coordLaplacian3 f := fun _ => rfl
  have hG : kirchhoffGreen3 k = helmholtzGreen3 k := rfl
  set P : E3 → ℂ := fun z => χ z * u z with hPdef
  set φ : E3 → ℂ := fun y => P (x₀ + y) with hφdef
  have hPsmooth : ContDiff ℝ 2 P := hχ.mul hu
  have hφsmooth : ContDiff ℝ 2 φ := hPsmooth.comp (contDiff_const.add contDiff_id)
  have hφsupp : HasCompactSupport φ :=
    (hχSupport.mul_right (f' := u)).comp_isClosedEmbedding
      (Homeomorph.addLeft x₀).isClosedEmbedding
  have hFund := helmholtzGreen3_fundamental_solution k φ hφsmooth hφsupp
  set H : E3 → ℂ := fun x => 2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x
    with hHdef
  have hpoint : ∀ y, helmholtzGreen3 k y * (coordLaplacian3 φ y + (k : ℂ) ^ 2 * φ y) =
      helmholtzGreen3 k y * H (x₀ + y) := by
    intro y
    congr 1
    have htrans : coordLaplacian3 φ y = kirchhoffLaplacian3 P (x₀ + y) :=
      kirchhoffLaplacian3_comp_add_left P x₀ y
    rw [htrans, hPdef, kirchhoffLaplacian3_mul χ u hχ hu]
    have hzero : χ (x₀ + y) * (kirchhoffLaplacian3 u (x₀ + y) + (k : ℂ) ^ 2 * u (x₀ + y)) = 0 := by
      by_cases hmem : x₀ + y ∈ tsupport χ
      · rw [hHelmholtz _ hmem, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hmem, zero_mul]
    simp only [hφdef, hHdef]
    linear_combination hzero
  simp_rw [hpoint] at hFund
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure E3))
    (fun y => helmholtzGreen3 k y * H (x₀ + y)) x₀
  simp only [add_sub_cancel] at hshift
  rw [hG, hshift, hFund]
  simp [hφdef, hPdef]

/-- **Kirchhoff–Helmholtz cutoff representation formula.** If `u` solves the Helmholtz equation
on the support of a compactly supported `C²` cutoff `χ` that equals `1` near `x₀`, then
`u(x₀) = -∫ G(x - x₀) (2∇χ·∇u + uΔχ)`. -/
theorem kirchhoff_cutoff_representation (k : ℝ) (u χ : E3 → ℂ) (x₀ : E3)
    (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hχSupport : HasCompactSupport χ)
    (hHelmholtz : ∀ x ∈ tsupport χ, kirchhoffLaplacian3 u x + (k : ℂ) ^ 2 * u x = 0)
    (hOneNear : ∀ᶠ x in 𝓝 x₀, χ x = 1) :
    u x₀ = -∫ x, kirchhoffGreen3 k (x - x₀) *
      (2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x) := by
  have h1 : χ x₀ = 1 := hOneNear.self_of_nhds
  have h := kirchhoff_cutoff_representation_general k u χ x₀ hu hχ hχSupport hHelmholtz
  rwa [h1, one_mul] at h

/-- Where the cutoff is locally constant equal to `1`, the integrand of the representation
formula vanishes: the kernel is never evaluated near its singularity. -/
theorem kirchhoff_cutoff_integrand_eventually_zero (u χ : E3 → ℂ) (x₀ : E3)
    (hOneNear : ∀ᶠ x in 𝓝 x₀, χ x = 1) :
    ∀ᶠ x in 𝓝 x₀, 2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x = 0 := by
  have hD : ∀ᶠ y in 𝓝 x₀, ∀ᶠ z in 𝓝 y, fderiv ℝ χ z = 0 := by
    filter_upwards [eventually_eventually_nhds.2 (eventually_eventually_nhds.2 hOneNear)]
      with y hy
    filter_upwards [hy] with z hz
    have hconst : χ =ᶠ[𝓝 z] fun _ => (1 : ℂ) := hz
    rw [hconst.fderiv_eq]
    exact fderiv_const_apply _
  filter_upwards [hD] with y hy
  have hy0 : fderiv ℝ χ y = 0 := hy.self_of_nhds
  have hsecond : ∀ v : E3, fderiv ℝ (fun z => fderiv ℝ χ z v) y = 0 := by
    intro v
    have hev : (fun z => fderiv ℝ χ z v) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [hy] with z hz
      simp [hz]
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  simp [kirchhoffGradDot3, kirchhoffLaplacian3, hy0, hsecond]

end Coelestis.Electromagnetism
