import Mathlib
import Coelestis.Electromagnetism.KirchhoffCutoffRepresentation
import Coelestis.Electromagnetism.KirchhoffBoxGreenIdentity

/-!
# EL-10 · Kirchhoff–Helmholtz boundary integral on a rectangular box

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
  have hD : (fun y => fderiv ℝ f y) =ᶠ[𝓝 x] fun y => fderiv ℝ g y := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq
  unfold kirchhoffLaplacian3
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ)) := by
    filter_upwards [hD] with y hy
    rw [hy]
  rw [hi.fderiv_eq]

/-- The partial derivative only depends on the germ of the function. -/
theorem kirchhoffPartial3_congr {f g : E3 → ℂ} {x : E3} (i : Fin 3) (hfg : f =ᶠ[𝓝 x] g) :
    kirchhoffPartial3 f i x = kirchhoffPartial3 g i x := by
  unfold kirchhoffPartial3
  rw [hfg.fderiv_eq]

/-- The Green current only depends on the germs of the two functions. -/
theorem kirchhoffGreenFlux3_congr {f f' g g' : E3 → ℂ} {x : E3} (i : Fin 3)
    (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 x] g') :
    kirchhoffGreenFlux3 f g i x = kirchhoffGreenFlux3 f' g' i x := by
  unfold kirchhoffGreenFlux3
  rw [hf.self_of_nhds, hg.self_of_nhds, kirchhoffPartial3_congr i hf, kirchhoffPartial3_congr i hg]

/-- The coordinate Laplacian of a function vanishing near `x` is zero at `x`. -/
theorem kirchhoffLaplacian3_eq_zero_of_eventually {f : E3 → ℂ} {x : E3}
    (hf : f =ᶠ[𝓝 x] fun _ => (0 : ℂ)) : kirchhoffLaplacian3 f x = 0 := by
  rw [kirchhoffLaplacian3_congr hf]
  simp [kirchhoffLaplacian3]

/-- Linearity of the coordinate Laplacian on `C²` functions (difference). -/
theorem kirchhoffLaplacian3_sub (f g : E3 → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E3) :
    kirchhoffLaplacian3 (fun y => f y - g y) x =
      kirchhoffLaplacian3 f x - kirchhoffLaplacian3 g x := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDf : ∀ v : E3, Differentiable ℝ (fun y => fderiv ℝ f y v) := fun v =>
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  have hDg : ∀ v : E3, Differentiable ℝ (fun y => fderiv ℝ g y v) := fun v =>
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  have hfirst : ∀ v : E3, (fun y => fderiv ℝ (fun y => f y - g y) y v) =
      fun y => fderiv ℝ f y v - fderiv ℝ g y v := by
    intro v; funext y
    rw [fderiv_fun_sub (hdf y) (hdg y)]
    simp
  unfold kirchhoffLaplacian3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfirst, fderiv_fun_sub (hDf _ x) (hDg _ x)]
  simp

/-- The translated Green function `G(· - x₀)` solves the Helmholtz equation off `x₀`. -/
theorem kirchhoffGreen3_shift_helmholtz (k : ℝ) (x₀ x : E3) (hx : x ≠ x₀) :
    kirchhoffLaplacian3 (fun y => kirchhoffGreen3 k (y - x₀)) x +
      (k : ℂ) ^ 2 * kirchhoffGreen3 k (x - x₀) = 0 := by
  have hfun : (fun y => kirchhoffGreen3 k (y - x₀)) = fun y => kirchhoffGreen3 k (-x₀ + y) := by
    funext y; rw [sub_eq_neg_add]
  rw [hfun, kirchhoffLaplacian3_comp_add_left, show -x₀ + x = x - x₀ by abel]
  exact helmholtzGreen3_helmholtz k (x - x₀) (sub_ne_zero.2 hx)

/-- The Green function is `C²` away from its pole. -/
theorem contDiffAt_kirchhoffGreen3 (k : ℝ) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (kirchhoffGreen3 k) y := by
  have hn : ContDiffAt ℝ 2 (fun z : E3 => ((‖z‖ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_norm ℝ hy)
  have hnum : ContDiffAt ℝ 2 (fun z : E3 => Complex.exp (Complex.I * k * ‖z‖)) y :=
    Complex.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul hn)
  have hden : ContDiffAt ℝ 2 (fun z : E3 => 4 * (π : ℂ) * ‖z‖) y := contDiffAt_const.mul hn
  have hden0 : (4 * (π : ℂ) * ‖y‖) ≠ 0 := by
    have : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) this
  have h := hnum.mul (hden.inv hden0)
  have hfun : kirchhoffGreen3 k =
      fun z : E3 => Complex.exp (Complex.I * k * ‖z‖) * (fun z : E3 => 4 * (π : ℂ) * ‖z‖)⁻¹ z := by
    funext z; simp [kirchhoffGreen3, div_eq_mul_inv]
  rw [hfun]
  exact h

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
  let e : (Fin 3 → ℝ) ≃L[ℝ] E3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have he : ∀ y, e y = WithLp.toLp 2 y := fun _ => rfl
  have hpart : ∀ (f : E3 → ℂ) (y : Fin 3 → ℝ) (i : Fin 3),
      fderiv ℝ (f ∘ e) y (kirchhoffBoxAxis i) = kirchhoffPartial3 f i (WithLp.toLp 2 y) := by
    intro f y i
    rw [ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  have hlap : ∀ (f : E3 → ℂ) (y : Fin 3 → ℝ),
      ∑ i, fderiv ℝ (fun y => kirchhoffPartial3 f i (WithLp.toLp 2 y)) y (kirchhoffBoxAxis i) =
        kirchhoffLaplacian3 f (WithLp.toLp 2 y) := by
    intro f y
    unfold kirchhoffLaplacian3
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hpart (fun p => kirchhoffPartial3 f i p) y i
  have hwe : ContDiff ℝ 2 (w ∘ e) := hw.comp e.contDiff
  have hge : ContDiff ℝ 2 (g ∘ e) := hg.comp e.contDiff
  have hD1 : ∀ (f : (Fin 3 → ℝ) → ℂ), ContDiff ℝ 2 f → ∀ i : Fin 3,
      ContDiff ℝ 1 (fun y => fderiv ℝ f y (kirchhoffBoxAxis i)) := fun f hf i =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcontLap : ∀ (f : (Fin 3 → ℝ) → ℂ), ContDiff ℝ 2 f →
      Continuous (fun x => ∑ i : Fin 3,
        fderiv ℝ (fun y => fderiv ℝ f y (kirchhoffBoxAxis i)) x (kirchhoffBoxAxis i)) := by
    intro f hf
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hD1 f hf i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hInt : IntegrableOn (fun x =>
      (w ∘ e) x * (∑ i, fderiv ℝ (fun y => fderiv ℝ (g ∘ e) y (kirchhoffBoxAxis i)) x
          (kirchhoffBoxAxis i)) -
        (g ∘ e) x * (∑ i, fderiv ℝ (fun y => fderiv ℝ (w ∘ e) y (kirchhoffBoxAxis i)) x
          (kirchhoffBoxAxis i))) (Icc a b) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    exact (hwe.continuous.mul (hcontLap _ hge)).sub (hge.continuous.mul (hcontLap _ hwe))
  have h := kirchhoff_box_green_identity a b hab (w ∘ e) (g ∘ e)
    (fun y => fderiv ℝ (w ∘ e) y) (fun y => fderiv ℝ (g ∘ e) y)
    (fun i x => fderiv ℝ (fun y => fderiv ℝ (w ∘ e) y (kirchhoffBoxAxis i)) x)
    (fun i x => fderiv ℝ (fun y => fderiv ℝ (g ∘ e) y (kirchhoffBoxAxis i)) x)
    (fun x => (hwe.differentiable (by norm_num) x).hasFDerivAt)
    (fun x => (hge.differentiable (by norm_num) x).hasFDerivAt)
    (fun i x => ((hD1 _ hwe i).differentiable (by norm_num) x).hasFDerivAt)
    (fun i x => ((hD1 _ hge i).differentiable (by norm_num) x).hasFDerivAt)
    hInt
  simp only [hpart, Function.comp_apply, he] at h
  simp only [hlap] at h
  simpa only [kirchhoffGreenFlux3] using h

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
  classical
  -- the open box and a ball around `x₀` inside it
  set U : Set E3 := {x | ∀ i, a i < x i ∧ x i < b i} with hUdef
  have hUopen : IsOpen U := by
    have hU : U = ⋂ i, ({x : E3 | a i < x i} ∩ {x | x i < b i}) := by
      ext x; simp [hUdef, Set.mem_iInter]
    rw [hU]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUopen x₀ hInside
  set r : ℝ := ε / 5 with hrdef
  have hr : 0 < r := by positivity
  have hclosed : Metric.closedBall x₀ (4 * r) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith : 4 * r < ε)).trans hball
  have hfar : ∀ p : E3, p ∉ U → 4 * r < dist p x₀ := by
    intro p hp
    by_contra hcon
    exact hp (hclosed (Metric.mem_closedBall.2 (not_lt.1 hcon)))
  have hab : a ≤ b := fun i => ((hInside i).1.trans (hInside i).2).le
  -- the two cutoffs
  let ψ₁ : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  let ψ : ContDiffBump x₀ := ⟨3 * r, 4 * r, by positivity, by linarith⟩
  set χ₁ : E3 → ℂ := fun x => ((ψ₁ x : ℝ) : ℂ) with hχ₁def
  set χ : E3 → ℂ := fun x => ((ψ x : ℝ) : ℂ) with hχdef
  have hχ₁ : ContDiff ℝ 2 χ₁ := Complex.ofRealCLM.contDiff.comp ψ₁.contDiff
  have hχ : ContDiff ℝ 2 χ := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hχ₁one : ∀ x, dist x x₀ ≤ r → χ₁ x = 1 := fun x hx => by
    simp [hχ₁def, ψ₁.one_of_mem_closedBall (Metric.mem_closedBall.2 hx)]
  have hχ₁zero : ∀ x, 2 * r ≤ dist x x₀ → χ₁ x = 0 := fun x hx => by
    simp [hχ₁def, ψ₁.zero_of_le_dist hx]
  have hχone : ∀ x, dist x x₀ ≤ 3 * r → χ x = 1 := fun x hx => by
    simp [hχdef, ψ.one_of_mem_closedBall (Metric.mem_closedBall.2 hx)]
  have hχzero : ∀ x, 4 * r ≤ dist x x₀ → χ x = 0 := fun x hx => by
    simp [hχdef, ψ.zero_of_le_dist hx]
  -- auxiliary fields
  set G' : E3 → ℂ := fun y => kirchhoffGreen3 k (y - x₀) with hG'def
  set H : E3 → ℂ := fun x => G' x * (1 - χ₁ x) with hHdef
  set w : E3 → ℂ := fun x => u x - χ x * u x with hwdef
  have hw : ContDiff ℝ 2 w := hu.sub (hχ.mul hu)
  -- germs
  have nhds_gt : ∀ (c : ℝ) (x : E3), c < dist x x₀ → ∀ᶠ y in 𝓝 x, c < dist y x₀ :=
    fun c x hx => (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx
  have nhds_lt : ∀ (c : ℝ) (x : E3), dist x x₀ < c → ∀ᶠ y in 𝓝 x, dist y x₀ < c :=
    fun c x hx => (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hx
  have hHG : ∀ x, 2 * r < dist x x₀ → H =ᶠ[𝓝 x] G' := fun x hx => by
    filter_upwards [nhds_gt _ x hx] with y hy
    simp [hHdef, hχ₁zero y hy.le]
  have hH0 : ∀ x, dist x x₀ < r → H =ᶠ[𝓝 x] fun _ => (0 : ℂ) := fun x hx => by
    filter_upwards [nhds_lt _ x hx] with y hy
    simp [hHdef, hχ₁one y hy.le]
  have hw0 : ∀ x, dist x x₀ < 3 * r → w =ᶠ[𝓝 x] fun _ => (0 : ℂ) := fun x hx => by
    filter_upwards [nhds_lt _ x hx] with y hy
    simp [hwdef, hχone y hy.le]
  have hwu : ∀ x, 4 * r < dist x x₀ → w =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [nhds_gt _ x hx] with y hy
    simp [hwdef, hχzero y hy.le]
  have hχ0 : ∀ x, 4 * r < dist x x₀ → χ =ᶠ[𝓝 x] fun _ => (0 : ℂ) := fun x hx => by
    filter_upwards [nhds_gt _ x hx] with y hy
    exact hχzero y hy.le
  -- `H` is `C²`: the pole is cut out
  have hH : ContDiff ℝ 2 H := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = x₀
    · subst hx
      exact contDiffAt_const.congr_of_eventuallyEq (hH0 _ (by simpa using hr))
    · have hG : ContDiffAt ℝ 2 G' x :=
        (contDiffAt_kirchhoffGreen3 k (sub_ne_zero.2 hx)).comp x
          (contDiffAt_id.sub contDiffAt_const)
      exact hG.mul (contDiffAt_const.sub hχ₁.contDiffAt)
  -- the cutoff representation
  have hχSupp : HasCompactSupport χ := ψ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hTsupp : tsupport χ ⊆ U := by
    refine (tsupport_comp_subset Complex.ofReal_zero (ψ : E3 → ℝ)).trans ?_
    rw [ψ.tsupport_eq]
    exact hclosed
  have hInU : ∀ x ∈ U, ∀ i, x i ∈ Icc (a i) (b i) := fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩
  have hOne : ∀ᶠ x in 𝓝 x₀, χ x = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds x₀ (by positivity : 0 < 3 * r)] with x hx
    exact hχone x (Metric.mem_closedBall.1 hx)
  have hrep := kirchhoff_cutoff_representation k u χ x₀ hu hχ hχSupp
    (fun x hx => hHelmholtz x (hInU x (hTsupp hx))) hOne
  set S : E3 → ℂ := fun x => 2 * kirchhoffGradDot3 χ u x + u x * kirchhoffLaplacian3 χ x
    with hSdef
  -- (P1) on the box, `S = -(Δ + k²) w`
  have hP1 : ∀ x : E3, (∀ i, x i ∈ Icc (a i) (b i)) →
      S x = -(kirchhoffLaplacian3 w x + (k : ℂ) ^ 2 * w x) := by
    intro x hx
    have hL := hHelmholtz x hx
    have hΔw : kirchhoffLaplacian3 w x =
        kirchhoffLaplacian3 u x - (χ x * kirchhoffLaplacian3 u x + 2 * kirchhoffGradDot3 χ u x +
          u x * kirchhoffLaplacian3 χ x) := by
      rw [hwdef, kirchhoffLaplacian3_sub u (fun y => χ y * u y) hu (hχ.mul hu),
        kirchhoffLaplacian3_mul χ u hχ hu]
    rw [hΔw, hSdef, hwdef]
    linear_combination (1 - χ x) * hL
  -- (P2) the kernel may be replaced by the regular field `H`
  have hP2 : ∀ x : E3, G' x * (kirchhoffLaplacian3 w x + (k : ℂ) ^ 2 * w x) =
      H x * (kirchhoffLaplacian3 w x + (k : ℂ) ^ 2 * w x) := by
    intro x
    by_cases hx : 2 * r < dist x x₀
    · rw [(hHG x hx).self_of_nhds]
    · have hx3 : dist x x₀ < 3 * r := by linarith [not_lt.1 hx]
      have h0 := hw0 x hx3
      rw [kirchhoffLaplacian3_eq_zero_of_eventually h0, h0.self_of_nhds]
      ring
  -- (P3) `w (Δ + k²) H = 0` everywhere
  have hP3 : ∀ x : E3, w x * (kirchhoffLaplacian3 H x + (k : ℂ) ^ 2 * H x) = 0 := by
    intro x
    by_cases hx : dist x x₀ < 3 * r
    · rw [(hw0 x hx).self_of_nhds, zero_mul]
    · have hx2 : 2 * r < dist x x₀ := by linarith [not_lt.1 hx]
      have hne : x ≠ x₀ := by
        intro h; rw [h, dist_self] at hx2; linarith
      rw [kirchhoffLaplacian3_congr (hHG x hx2), (hHG x hx2).self_of_nhds,
        kirchhoffGreen3_shift_helmholtz k x₀ x hne, mul_zero]
  -- (P4) `S` vanishes off the closed ball of radius `4r`
  have hP4 : ∀ x : E3, 4 * r < dist x x₀ → S x = 0 := by
    intro x hx
    have h0 := hχ0 x hx
    have hfd : fderiv ℝ χ x = 0 := by
      rw [h0.fderiv_eq]; exact fderiv_const_apply _
    simp [hSdef, kirchhoffGradDot3, hfd, kirchhoffLaplacian3_eq_zero_of_eventually h0]
  -- (P5) face integrands
  have hface : ∀ (i : Fin 3) (c : ℝ) (z : Fin 2 → ℝ), (c = a i ∨ c = b i) →
      kirchhoffGreenFlux3 w H i (WithLp.toLp 2 (Fin.insertNth i c z)) =
        -kirchhoffGreenFlux3 G' u i (WithLp.toLp 2 (Fin.insertNth i c z)) := by
    intro i c z hc
    set p : E3 := WithLp.toLp 2 (Fin.insertNth i c z)
    have hpi : p i = c := by simp [p]
    have hpU : p ∉ U := by
      intro hp
      rcases hc with hc | hc
      · have := (hp i).1; rw [hpi, hc] at this; exact lt_irrefl _ this
      · have := (hp i).2; rw [hpi, hc] at this; exact lt_irrefl _ this
    have hpfar := hfar p hpU
    rw [kirchhoffGreenFlux3_congr i (hwu p hpfar) (hHG p (by linarith))]
    unfold kirchhoffGreenFlux3
    ring
  -- assemble
  have hvol : (∫ x, G' x * S x) =
      ∫ y in Icc a b, (w (WithLp.toLp 2 y) * kirchhoffLaplacian3 H (WithLp.toLp 2 y) -
        H (WithLp.toLp 2 y) * kirchhoffLaplacian3 w (WithLp.toLp 2 y)) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding (fun x => G' x * S x)
    rw [← hmp]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)]
    · refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      have hx : ∀ i, (WithLp.toLp 2 y : E3) i ∈ Icc (a i) (b i) := fun i => ⟨hy.1 i, hy.2 i⟩
      have h3 := hP3 (WithLp.toLp 2 y)
      rw [hP1 _ hx, mul_neg, hP2]
      linear_combination -h3
    · intro y hy
      have hpU : (WithLp.toLp 2 y : E3) ∉ U := fun hp => hy ⟨fun i => (hp i).1.le, fun i => (hp i).2.le⟩
      rw [hP4 _ (hfar _ hpU), mul_zero]
  have hbox := kirchhoff_box_green_identity_euclidean a b hab w H hw hH
  rw [← hvol] at hbox
  have hface_b : ∀ i (z : Fin 2 → ℝ), kirchhoffGreenFlux3 w H i (WithLp.toLp 2 (Fin.insertNth i (b i) z)) =
      -kirchhoffGreenFlux3 G' u i (WithLp.toLp 2 (Fin.insertNth i (b i) z)) :=
    fun i z => hface i (b i) z (Or.inr rfl)
  have hface_a : ∀ i (z : Fin 2 → ℝ), kirchhoffGreenFlux3 w H i (WithLp.toLp 2 (Fin.insertNth i (a i) z)) =
      -kirchhoffGreenFlux3 G' u i (WithLp.toLp 2 (Fin.insertNth i (a i) z)) :=
    fun i z => hface i (a i) z (Or.inl rfl)
  simp only [hface_b, hface_a, integral_neg, neg_sub_neg] at hbox
  rw [hrep]
  change -(∫ x, G' x * S x) = _
  rw [hbox, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Coelestis.Electromagnetism
