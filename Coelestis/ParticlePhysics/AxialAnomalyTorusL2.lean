import Coelestis.ParticlePhysics.AxialAnomalyFourDimKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Algebra.Order.ToIntervalMod
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space

/-!
# The `L²` inner product on magnetic-torus spinors and all four-dimensional zero modes (PP-10)

Theory: on the magnetic torus, the planar Dirac operator `D̸ = [[0, i a†], [−i a, 0]]` is
symmetric for the `L²` inner product over a fundamental cell. As a consequence:
* every zero mode of the four-dimensional operator `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` on
  `T² × T²` is a sum of products of planar zero modes;
* `ker D̸₄` has dimension `N₁N₂`, and all its elements have chirality `+`.

Setting (units `ħ = c = 1`, charge absorbed in `K = eB > 0`).
* Spinors: pairs of smooth functions `ψ : ℝ² → ℂ` with `ψ(x, y + L_y) = ψ(x, y)` and
  `ψ(x + Lₓ, y) = e^{iKLₓy}ψ(x, y)` (`TorusSpinor`, from `AxialAnomalyTorusDirac`).
* Inner product: `⟪ψ, φ⟫ = ∫_{[0,Lₓ]×[0,L_y]} (ψ̄₊φ₊ + ψ̄₋φ₋)`. Under the magnetic boundary
  conditions the integrand `ψ̄φ` is doubly periodic, so the cell integral is the integral over
  the torus.
* `TorusL2` is the space of smooth spinors with this inner product: an inner-product space,
  not complete.
Assumptions: `Lₓ, L_y > 0`, entered as `Fact` instances, because the inner product is definite
only then.

Results.
* `spinorInner` is an inner product. Positivity is by continuity: a continuous nonnegative
  integrand with zero integral vanishes on the open cell, hence on its closure. The vanishing
  spreads to the plane through the boundary conditions.
* `cell_lower_adjoint`: `∫ \overline{a u}·v = ∫ ū·a†v`, so `a†` is the `L²` adjoint of `a` on the
  torus. This is integration by parts in `x` and in `y`; the boundary terms cancel because the
  twist phase has modulus one.
* `l2Dirac_isSymmetric`: `D̸` is symmetric. `l2Chirality_isSymmetric`: `γ⁵ = σ₃` is symmetric.
* `l2Dirac_ker_sq`: `ker D̸² = ker D̸`; and `l2Dirac_sq_nonneg`: `⟪ψ, D̸²ψ⟫ ≥ 0`.
* `torus_four_dim_all_zero_modes`: on the algebraic tensor product
  `TorusL2 K₁ L₀ L₁ ⊗ TorusL2 K₂ L₂ L₃`, `ker D̸₄` is exactly the image of
  `ker D̸₁ ⊗ ker D̸₂`, has dimension `N₁N₂`, and has chirality `+`.

Not covered.
* The Hilbert-space completion `L²(T²)` and essential self-adjointness of `D̸`, so that the
  zero modes of the closure are identified with the smooth ones. This needs completeness of the
  Landau-level basis or elliptic regularity.
* The realization of the algebraic tensor product as functions on `T⁴`: a smooth function on
  `T⁴` is in general an infinite sum of products, not a finite one.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `torusCell`,
`isCompact_torusCell`, `integrableOn_cell`, `cell_eq_zero_of_integral`, `norm_shift`,
`eq_zero_of_cell`, `continuous_torusSmooth`, `spinorDensity`, `continuous_spinorDensity`,
`spinorInner`, `spinorInner_self`, `spinorInner_re_nonneg`, `spinorInner_conj`,
`spinorInner_add_left`, `spinorInner_smul_left`, `spinorInner_definite`, `TorusL2`, `torusL2Core`,
`torusL2_inner_def`, the four `TorusL2` instances.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate

noncomputable section

/-! ## Integrals over the fundamental cell -/

section Cell

variable {Lx Ly : ℝ}

/-- Fubini on the cell, `x` outside. -/
theorem cell_integral_eq_xy (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∫ p in torusCell Lx Ly, F p = ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, F (x, y) := by
  have hI : IntegrableOn F (Icc (0 : ℝ) Lx ×ˢ Icc (0 : ℝ) Ly)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]; exact integrableOn_cell hF
  rw [torusCell, Measure.volume_eq_prod, setIntegral_prod F hI, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hLx]
  congr 1
  funext x
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLy]

/-- Fubini on the cell, `y` outside. -/
theorem cell_integral_eq_yx (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∫ p in torusCell Lx Ly, F p = ∫ y in (0 : ℝ)..Ly, ∫ x in (0 : ℝ)..Lx, F (x, y) := by
  have hS := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Icc (0 : ℝ) Lx) (Icc (0 : ℝ) Ly) F
  have hF' : Continuous fun z : ℝ × ℝ => F z.swap := hF.comp continuous_swap
  have hI : IntegrableOn (fun z : ℝ × ℝ => F z.swap) (Icc (0 : ℝ) Ly ×ˢ Icc (0 : ℝ) Lx)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]; exact integrableOn_cell hF'
  rw [torusCell, Measure.volume_eq_prod, ← hS, setIntegral_prod _ hI,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLy]
  congr 1
  funext y
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLx]
  rfl

end Cell

/-! ## Reduction to the cell by the magnetic boundary conditions -/

section Reduce

variable {K Lx Ly : ℝ}

end Reduce

/-! ## The inner product on smooth spinors -/

section Inner

variable {K Lx Ly : ℝ}

end Inner

/-! ## Integration by parts on the cell: `a†` is the adjoint of `a` -/

section Adjoint

variable {K Lx Ly : ℝ}

private lemma conj_phase_mul_phase (r : ℝ) : conj (cexp (↑r * I)) * cexp (↑r * I) = 1 := by
  rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

/-- Integration by parts in `x` over the cell; the boundary terms at `x = 0, Lₓ` cancel because
the twist phase has modulus one. -/
theorem cell_ibp_x (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (partialX u p.1 p.2) * v p.1 p.2 =
      -∫ p in torusCell Lx Ly, conj (u p.1 p.2) * partialX v p.1 p.2 := by
  obtain ⟨huC, -, huq⟩ := hu
  obtain ⟨hvC, -, hvq⟩ := hv
  have hDu : Differentiable ℝ (Function.uncurry u) := huC.differentiable one_ne_zero
  have hDv : Differentiable ℝ (Function.uncurry v) := hvC.differentiable one_ne_zero
  have cu : Continuous fun p : ℝ × ℝ => u p.1 p.2 := huC.continuous
  have cv : Continuous fun p : ℝ × ℝ => v p.1 p.2 := hvC.continuous
  have cux : Continuous fun p : ℝ × ℝ => partialX u p.1 p.2 := continuous_partialX huC
  have cvx : Continuous fun p : ℝ × ℝ => partialX v p.1 p.2 := continuous_partialX hvC
  rw [cell_integral_eq_yx hLx hLy (F := fun p : ℝ × ℝ => conj (partialX u p.1 p.2) * v p.1 p.2)
      ((Complex.continuous_conj.comp cux).mul cv),
    cell_integral_eq_yx hLx hLy (F := fun p : ℝ × ℝ => conj (u p.1 p.2) * partialX v p.1 p.2)
      ((Complex.continuous_conj.comp cu).mul cvx),
    ← intervalIntegral.integral_neg]
  congr 1
  funext y
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := Lx)
    (u := fun x => conj (u x y)) (u' := fun x => conj (partialX u x y))
    (v := fun x => v x y) (v' := fun x => partialX v x y)
    (fun x _ => (hasDerivAt_partialX (hDu (x, y))).star)
    (fun x _ => hasDerivAt_partialX (hDv (x, y)))
    ((Complex.continuous_conj.comp (cux.comp (Continuous.prodMk_left y))).intervalIntegrable _ _)
    ((cvx.comp (Continuous.prodMk_left y)).intervalIntegrable _ _)
  have hb : conj (u Lx y) * v Lx y - conj (u 0 y) * v 0 y = 0 := by
    have h1 := huq 0 y
    have h2 := hvq 0 y
    rw [zero_add] at h1 h2
    rw [h1, h2, map_mul]
    linear_combination (conj (u 0 y) * v 0 y) * conj_phase_mul_phase (K * Lx * y)
  dsimp only at hibp ⊢
  rw [hibp]
  linear_combination hb

/-- Integration by parts in `y` over the cell; the boundary terms cancel by periodicity. -/
theorem cell_ibp_y (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (partialY u p.1 p.2) * v p.1 p.2 =
      -∫ p in torusCell Lx Ly, conj (u p.1 p.2) * partialY v p.1 p.2 := by
  obtain ⟨huC, hup, -⟩ := hu
  obtain ⟨hvC, hvp, -⟩ := hv
  have hDu : Differentiable ℝ (Function.uncurry u) := huC.differentiable one_ne_zero
  have hDv : Differentiable ℝ (Function.uncurry v) := hvC.differentiable one_ne_zero
  have cu : Continuous fun p : ℝ × ℝ => u p.1 p.2 := huC.continuous
  have cv : Continuous fun p : ℝ × ℝ => v p.1 p.2 := hvC.continuous
  have cuy : Continuous fun p : ℝ × ℝ => partialY u p.1 p.2 := continuous_partialY huC
  have cvy : Continuous fun p : ℝ × ℝ => partialY v p.1 p.2 := continuous_partialY hvC
  rw [cell_integral_eq_xy hLx hLy (F := fun p : ℝ × ℝ => conj (partialY u p.1 p.2) * v p.1 p.2)
      ((Complex.continuous_conj.comp cuy).mul cv),
    cell_integral_eq_xy hLx hLy (F := fun p : ℝ × ℝ => conj (u p.1 p.2) * partialY v p.1 p.2)
      ((Complex.continuous_conj.comp cu).mul cvy),
    ← intervalIntegral.integral_neg]
  congr 1
  funext x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := Ly)
    (u := fun y => conj (u x y)) (u' := fun y => conj (partialY u x y))
    (v := fun y => v x y) (v' := fun y => partialY v x y)
    (fun y _ => (hasDerivAt_partialY (hDu (x, y))).star)
    (fun y _ => hasDerivAt_partialY (hDv (x, y)))
    ((Complex.continuous_conj.comp (cuy.comp (Continuous.prodMk_right x))).intervalIntegrable _ _)
    ((cvy.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
  have hb : conj (u x Ly) * v x Ly - conj (u x 0) * v x 0 = 0 := by
    have h1 := hup x 0
    have h2 := hvp x 0
    rw [zero_add] at h1 h2
    rw [h1, h2]
    ring
  dsimp only at hibp ⊢
  rw [hibp]
  linear_combination hb

/-- Linearity of the cell integral for continuous integrands. -/
theorem cell_integral_lin (c₁ c₂ : ℂ) {F G : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hG : Continuous G) :
    ∫ p in torusCell Lx Ly, (c₁ * F p + c₂ * G p) =
      c₁ * (∫ p in torusCell Lx Ly, F p) + c₂ * ∫ p in torusCell Lx Ly, G p := by
  rw [integral_add (Integrable.const_mul (integrableOn_cell hF) c₁)
    (Integrable.const_mul (integrableOn_cell hG) c₂), integral_const_mul, integral_const_mul]

/-- **`a†` is the `L²` adjoint of `a` on the magnetic torus:**
`∫_{cell} \overline{a u}·v = ∫_{cell} ū·a†v` for `C¹` magnetic-torus functions. -/
theorem cell_lower_adjoint (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (landauLower K u p.1 p.2) * v p.1 p.2 =
      ∫ p in torusCell Lx Ly, conj (u p.1 p.2) * landauRaise K v p.1 p.2 := by
  have hx := cell_ibp_x hLx hLy hu hv
  have hy := cell_ibp_y hLx hLy hu hv
  obtain ⟨huC, -, -⟩ := hu
  obtain ⟨hvC, -, -⟩ := hv
  have cu : Continuous fun p : ℝ × ℝ => u p.1 p.2 := huC.continuous
  have cv : Continuous fun p : ℝ × ℝ => v p.1 p.2 := hvC.continuous
  have cux : Continuous fun p : ℝ × ℝ => partialX u p.1 p.2 := continuous_partialX huC
  have cvx : Continuous fun p : ℝ × ℝ => partialX v p.1 p.2 := continuous_partialX hvC
  have cuy : Continuous fun p : ℝ × ℝ => partialY u p.1 p.2 := continuous_partialY huC
  have cvy : Continuous fun p : ℝ × ℝ => partialY v p.1 p.2 := continuous_partialY hvC
  have ccu : Continuous fun p : ℝ × ℝ => conj (u p.1 p.2) := Complex.continuous_conj.comp cu
  have ccux : Continuous fun p : ℝ × ℝ => conj (partialX u p.1 p.2) :=
    Complex.continuous_conj.comp cux
  have ccuy : Continuous fun p : ℝ × ℝ => conj (partialY u p.1 p.2) :=
    Complex.continuous_conj.comp cuy
  have cK : Continuous fun p : ℝ × ℝ => ((K * p.1 : ℝ) : ℂ) := by fun_prop
  have hL : (fun p : ℝ × ℝ => conj (landauLower K u p.1 p.2) * v p.1 p.2) = fun p =>
      1 * (1 * (conj (partialX u p.1 p.2) * v p.1 p.2) +
        (-I) * (conj (partialY u p.1 p.2) * v p.1 p.2)) +
        1 * (((K * p.1 : ℝ) : ℂ) * (conj (u p.1 p.2) * v p.1 p.2)) := by
    funext p
    simp only [landauLower, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hR : (fun p : ℝ × ℝ => conj (u p.1 p.2) * landauRaise K v p.1 p.2) = fun p =>
      1 * ((-1) * (conj (u p.1 p.2) * partialX v p.1 p.2) +
        I * (conj (u p.1 p.2) * partialY v p.1 p.2)) +
        1 * (((K * p.1 : ℝ) : ℂ) * (conj (u p.1 p.2) * v p.1 p.2)) := by
    funext p
    simp only [landauRaise]
    ring
  have cA : Continuous fun p : ℝ × ℝ => conj (partialX u p.1 p.2) * v p.1 p.2 := ccux.mul cv
  have cB : Continuous fun p : ℝ × ℝ => conj (partialY u p.1 p.2) * v p.1 p.2 := ccuy.mul cv
  have cC : Continuous fun p : ℝ × ℝ =>
      ((K * p.1 : ℝ) : ℂ) * (conj (u p.1 p.2) * v p.1 p.2) := cK.mul (ccu.mul cv)
  have cA' : Continuous fun p : ℝ × ℝ => conj (u p.1 p.2) * partialX v p.1 p.2 := ccu.mul cvx
  have cB' : Continuous fun p : ℝ × ℝ => conj (u p.1 p.2) * partialY v p.1 p.2 := ccu.mul cvy
  have cAB : Continuous fun p : ℝ × ℝ => 1 * (conj (partialX u p.1 p.2) * v p.1 p.2) +
      (-I) * (conj (partialY u p.1 p.2) * v p.1 p.2) :=
    (continuous_const.mul cA).add (continuous_const.mul cB)
  have cAB' : Continuous fun p : ℝ × ℝ => (-1) * (conj (u p.1 p.2) * partialX v p.1 p.2) +
      I * (conj (u p.1 p.2) * partialY v p.1 p.2) :=
    (continuous_const.mul cA').add (continuous_const.mul cB')
  have l1 := cell_integral_lin (Lx := Lx) (Ly := Ly) 1 1 cAB cC
  have l2 := cell_integral_lin (Lx := Lx) (Ly := Ly) 1 (-I) cA cB
  have l3 := cell_integral_lin (Lx := Lx) (Ly := Ly) 1 1 cAB' cC
  have l4 := cell_integral_lin (Lx := Lx) (Ly := Ly) (-1) I cA' cB'
  rw [hL, hR, l1, l2, l3, l4, hx, hy]
  ring

/-- `a` is the `L²` adjoint of `a†`: `∫ \overline{a† u}·v = ∫ ū·a v`. -/
theorem cell_raise_adjoint (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (landauRaise K u p.1 p.2) * v p.1 p.2 =
      ∫ p in torusCell Lx Ly, conj (u p.1 p.2) * landauLower K v p.1 p.2 := by
  have h := cell_lower_adjoint hLx hLy hv hu
  have e1 : ∫ p in torusCell Lx Ly, conj (landauRaise K u p.1 p.2) * v p.1 p.2 =
      conj (∫ p in torusCell Lx Ly, conj (v p.1 p.2) * landauRaise K u p.1 p.2) := by
    rw [← integral_conj]
    congr 1
    funext p
    simp only [map_mul, Complex.conj_conj]
    ring
  have e2 : ∫ p in torusCell Lx Ly, conj (u p.1 p.2) * landauLower K v p.1 p.2 =
      conj (∫ p in torusCell Lx Ly, conj (landauLower K v p.1 p.2) * u p.1 p.2) := by
    rw [← integral_conj]
    congr 1
    funext p
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [e1, e2, h]

end Adjoint

/-! ## The pre-Hilbert space of smooth torus spinors -/

/-! ## `D̸` and `γ⁵` are symmetric -/

section Operators

variable {K Lx Ly : ℝ}

theorem continuous_landauLower_smooth (ψ : torusSmooth K Lx Ly) :
    Continuous fun p : ℝ × ℝ => landauLower K (ψ : ℝ → ℝ → ℂ) p.1 p.2 :=
  (landauLower_mem_smooth ψ.2).1.continuous

theorem continuous_landauRaise_smooth (ψ : torusSmooth K Lx Ly) :
    Continuous fun p : ℝ × ℝ => landauRaise K (ψ : ℝ → ℝ → ℂ) p.1 p.2 :=
  (landauRaise_mem_smooth ψ.2).1.continuous

/-- `⟪D̸ψ, φ⟫ = ⟪ψ, D̸φ⟫` for smooth magnetic-torus spinors. -/
theorem spinorInner_dirac (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (ψ φ : TorusSpinor K Lx Ly) :
    spinorInner (smoothDirac K Lx Ly ψ) φ = spinorInner ψ (smoothDirac K Lx Ly φ) := by
  have cP1 := continuous_torusSmooth ψ.1
  have cP2 := continuous_torusSmooth ψ.2
  have cQ1 := continuous_torusSmooth φ.1
  have cQ2 := continuous_torusSmooth φ.2
  have cF1 : Continuous fun p : ℝ × ℝ =>
      conj (landauRaise K (ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.1 : ℝ → ℝ → ℂ) p.1 p.2 :=
    (Complex.continuous_conj.comp (continuous_landauRaise_smooth ψ.2)).mul cQ1
  have cF2 : Continuous fun p : ℝ × ℝ =>
      conj (landauLower K (ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.2 : ℝ → ℝ → ℂ) p.1 p.2 :=
    (Complex.continuous_conj.comp (continuous_landauLower_smooth ψ.1)).mul cQ2
  have cG1 : Continuous fun p : ℝ × ℝ =>
      conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * landauRaise K (φ.2 : ℝ → ℝ → ℂ) p.1 p.2 :=
    (Complex.continuous_conj.comp cP1).mul (continuous_landauRaise_smooth φ.2)
  have cG2 : Continuous fun p : ℝ × ℝ =>
      conj ((ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * landauLower K (φ.1 : ℝ → ℝ → ℂ) p.1 p.2 :=
    (Complex.continuous_conj.comp cP2).mul (continuous_landauLower_smooth φ.1)
  have hL : spinorDensity (smoothDirac K Lx Ly ψ) φ = fun p =>
      (-I) * (conj (landauRaise K (ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.1 : ℝ → ℝ → ℂ) p.1 p.2) +
        I * (conj (landauLower K (ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.2 : ℝ → ℝ → ℂ) p.1 p.2) := by
    funext p
    show conj (I * landauRaise K (ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.1 : ℝ → ℝ → ℂ) p.1 p.2 +
        conj (-I * landauLower K (ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.2 : ℝ → ℝ → ℂ) p.1 p.2 = _
    simp only [map_mul, map_neg, Complex.conj_I]
    ring
  have hR : spinorDensity ψ (smoothDirac K Lx Ly φ) = fun p =>
      I * (conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * landauRaise K (φ.2 : ℝ → ℝ → ℂ) p.1 p.2) +
        (-I) * (conj ((ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * landauLower K (φ.1 : ℝ → ℝ → ℂ) p.1 p.2) := by
    funext p
    show conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (I * landauRaise K (φ.2 : ℝ → ℝ → ℂ) p.1 p.2) +
        conj ((ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (-I * landauLower K (φ.1 : ℝ → ℝ → ℂ) p.1 p.2) = _
    ring
  have a1 := cell_raise_adjoint hLx hLy (torusSmooth_le ψ.2.2) (torusSmooth_le φ.1.2)
  have a2 := cell_lower_adjoint hLx hLy (torusSmooth_le ψ.1.2) (torusSmooth_le φ.2.2)
  have l1 := cell_integral_lin (Lx := Lx) (Ly := Ly) (-I) I cF1 cF2
  have l2 := cell_integral_lin (Lx := Lx) (Ly := Ly) I (-I) cG1 cG2
  rw [spinorInner, spinorInner, hL, hR, l1, l2, a1, a2]
  ring

/-- `⟪γ⁵ψ, φ⟫ = ⟪ψ, γ⁵φ⟫`. -/
theorem spinorInner_chirality (ψ φ : TorusSpinor K Lx Ly) :
    spinorInner (smoothChirality K Lx Ly ψ) φ = spinorInner ψ (smoothChirality K Lx Ly φ) := by
  rw [spinorInner, spinorInner]
  congr 1
  funext p
  show conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.1 : ℝ → ℝ → ℂ) p.1 p.2 +
      conj (-(ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.2 : ℝ → ℝ → ℂ) p.1 p.2 =
    conj ((ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) * (φ.1 : ℝ → ℝ → ℂ) p.1 p.2 +
      conj ((ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) * (-(φ.2 : ℝ → ℝ → ℂ) p.1 p.2)
  simp only [map_neg]
  ring

/-- `D̸` on `TorusL2`. -/
def l2Dirac (K Lx Ly : ℝ) : Module.End ℂ (TorusL2 K Lx Ly) := smoothDirac K Lx Ly

/-- `γ⁵ = σ₃` on `TorusL2`. -/
def l2Chirality (K Lx Ly : ℝ) : Module.End ℂ (TorusL2 K Lx Ly) := smoothChirality K Lx Ly

/-- **`D̸` is symmetric** for the `L²` inner product on the magnetic torus. -/
theorem l2Dirac_isSymmetric [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (l2Dirac K Lx Ly).IsSymmetric :=
  fun ψ φ => spinorInner_dirac (le_of_lt Fact.out) (le_of_lt Fact.out) ψ φ

/-- `γ⁵` is symmetric. -/
theorem l2Chirality_isSymmetric [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (l2Chirality K Lx Ly).IsSymmetric :=
  fun ψ φ => spinorInner_chirality ψ φ

/-- `D̸²` is nonnegative: `re ⟪ψ, D̸²ψ⟫ = ‖D̸ψ‖² ≥ 0`. -/
theorem l2Dirac_sq_nonneg [Fact (0 < Lx)] [Fact (0 < Ly)] (ψ : TorusL2 K Lx Ly) :
    RCLike.re (inner ℂ ψ ((l2Dirac K Lx Ly * l2Dirac K Lx Ly) ψ)) =
      ‖l2Dirac K Lx Ly ψ‖ ^ 2 := by
  rw [mul_apply_eq_comp, ← l2Dirac_isSymmetric, inner_self_eq_norm_sq]

/-- `ker D̸² = ker D̸` on smooth magnetic-torus spinors. -/
theorem l2Dirac_ker_sq [Fact (0 < Lx)] [Fact (0 < Ly)] :
    LinearMap.ker (l2Dirac K Lx Ly * l2Dirac K Lx Ly) = LinearMap.ker (l2Dirac K Lx Ly) := by
  refine le_antisymm (fun ψ hψ => ?_) (fun ψ hψ => ?_)
  · have h := l2Dirac_sq_nonneg ψ
    rw [LinearMap.mem_ker.mp hψ, inner_zero_right, map_zero] at h
    have h2 : ‖l2Dirac K Lx Ly ψ‖ = 0 := by nlinarith [norm_nonneg (l2Dirac K Lx Ly ψ)]
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp h2)
  · rw [LinearMap.mem_ker, mul_apply_eq_comp, LinearMap.mem_ker.mp hψ, map_zero]

end Operators

/-! ## All zero modes on `T² × T²` -/

section FourDim

set_option synthInstance.maxHeartbeats 400000

/-- **All four-dimensional zero modes on `T² × T²`.** Fields `F₀₁ = b`, `F₂₃ = c`
(`K₁ = eb`, `K₂ = ec`) with flux quanta `N₁`, `N₂`. On the algebraic tensor product of the two
pre-Hilbert spaces of smooth magnetic-torus spinors, the kernel of
`D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` is exactly the span of products of planar zero modes; it has
dimension `N₁N₂`; every zero mode has chirality `γ⁵₁ ⊗ γ⁵₂ = +1`; and
`N₁N₂ = (1/32π²)(8K₁K₂)L₀L₁L₂L₃`, the integral of `(e²/32π²)ε^{μνρσ}F_{μν}F_{ρσ}`. -/
theorem torus_four_dim_all_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    LinearMap.ker (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)) =
        productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) ∧
      Module.finrank ℂ (LinearMap.ker
        (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))) = N₁ * N₂ ∧
      (∀ w ∈ LinearMap.ker
          (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)),
        chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w = w) ∧
      ((N₁ * N₂ : ℕ) : ℝ) =
        1 / (32 * Real.pi ^ 2) * (8 * K₁ * K₂) * (L₀ * L₁ * L₂ * L₃) := by
  have hL₁ : 0 < L₁ := Fact.out
  have hL₃ : 0 < L₃ := Fact.out
  obtain ⟨hfin₁, hdim₁, hchi₁⟩ := smoothDirac_ker_finrank hK₁ hL₁ N₁ hN₁ hFlux₁
  obtain ⟨hfin₂, hdim₂, hchi₂⟩ := smoothDirac_ker_finrank hK₂ hL₃ N₂ hN₂ hFlux₂
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₁ L₀ L₁)) := hfin₁
  have : FiniteDimensional ℂ (LinearMap.ker (l2Dirac K₂ L₂ L₃)) := hfin₂
  have hSq : l2Chirality K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁ = 1 := smoothChirality_sq
  have hAnti : l2Chirality K₁ L₀ L₁ * l2Dirac K₁ L₀ L₁ =
      -(l2Dirac K₁ L₀ L₁ * l2Chirality K₁ L₀ L₁) := smoothChirality_anticomm
  have hdim₁' : Module.finrank ℂ (LinearMap.ker (l2Dirac K₁ L₀ L₁)) = N₁ := hdim₁
  have hdim₂' : Module.finrank ℂ (LinearMap.ker (l2Dirac K₂ L₂ L₃)) = N₂ := hdim₂
  obtain ⟨hdim, hchi⟩ := dirac4_ker_spec (Γ₂ := l2Chirality K₂ L₂ L₃) l2Dirac_isSymmetric
    l2Chirality_isSymmetric l2Dirac_isSymmetric hSq hAnti hchi₁ hchi₂
  refine ⟨dirac4_ker_eq_productZeroModes l2Dirac_isSymmetric l2Chirality_isSymmetric
    l2Dirac_isSymmetric hSq hAnti, by rw [hdim, hdim₁', hdim₂'], hchi, ?_⟩
  exact (torus_four_dim_zero_modes hK₁ hK₂ hL₁ hL₃ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂).2.2.2.2

end FourDim

end

end Coelestis.ParticlePhysics
