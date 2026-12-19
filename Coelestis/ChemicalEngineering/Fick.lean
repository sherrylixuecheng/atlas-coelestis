import Coelestis.DefectsDiffusion.Darken
import Coelestis.Nonequilibrium.BrownianMotion

/-!
# CE-06 · Fick's laws of diffusion (proof)

Proofs of the statements in `CoelestisStatements/ChemicalEngineering/Fick.lean`, under the same
names. Catalogue id CE-06.

**Proof sketch.** Fick's first law is DD-07's `intrinsicFlux D c = −D ∂ₓc`. Since
`∂ₓ(−D ∂ₓc) = −∂ₓ(D ∂ₓc)` (Mathlib `deriv.neg`), the continuity equation `∂ₜc = −∂ₓJ` is
literally `∂ₜc = ∂ₓ(D ∂ₓc)`; for a constant `D` the factor comes out of the derivative
(`deriv_const_mul_field`), and for a differentiable `D` the product rule gives
`D′ ∂ₓc + D ∂ₓ²c`. A steady profile with constant `D ≠ 0` has `∂ₓ²c = 0`; on the line,
`is_const_of_deriv_eq_zero` applied twice makes `c` affine. On the slab `[0, L]` the
mean value theorem (`exists_deriv_eq_slope`) gives a point where `∂ₓc = (c₂ − c₁)/L`, and
`∂ₓ²c = 0` on the open slab (`IsOpen.is_const_of_deriv_eq_zero`) makes `∂ₓc` equal to that value
everywhere inside. The point-source solution is NE-02's `heatKernel_diffusion_equation`.
-/

namespace Coelestis.ChemicalEngineering

set_option autoImplicit false

open Coelestis.DefectsDiffusion Coelestis.Nonequilibrium Set

/-- CE-06.1 (Fick's second law, variable coefficient). If at `(t, x)` the concentration obeys the
continuity equation `∂c/∂t = −∂J/∂x` with Fick's flux `J = −D ∂c/∂x`, then
`∂c/∂t = ∂/∂x (D ∂c/∂x)` there. -/
theorem fick_second_law {D c : ℝ → ℝ → ℝ} {t x : ℝ}
    (hcont : HasDerivAt (fun s => c s x) (-deriv (intrinsicFlux (D t) (c t)) x) t) :
    HasDerivAt (fun s => c s x) (deriv (fun y => D t y * deriv (c t) y) x) t := by
  have hJ : intrinsicFlux (D t) (c t) = fun y => -(D t y * deriv (c t) y) := by
    funext y; simp [intrinsicFlux]
  simpa [hJ] using hcont

/-- CE-06.2 (expanded form). If moreover `D(t, ·)` and `∂c/∂x (t, ·)` are differentiable at `x`,
then `∂c/∂t = (∂D/∂x)(∂c/∂x) + D ∂²c/∂x²` at `(t, x)`. -/
theorem fick_second_law_expanded {D c : ℝ → ℝ → ℝ} {t x : ℝ}
    (hD : DifferentiableAt ℝ (D t) x) (hc : DifferentiableAt ℝ (deriv (c t)) x)
    (hcont : HasDerivAt (fun s => c s x) (-deriv (intrinsicFlux (D t) (c t)) x) t) :
    HasDerivAt (fun s => c s x)
      (deriv (D t) x * deriv (c t) x + D t x * deriv (deriv (c t)) x) t := by
  have h := fick_second_law hcont
  rwa [deriv_fun_mul hD hc] at h

/-- CE-06.3 (Fick's second law, constant coefficient). With a constant diffusion coefficient `D`,
continuity with Fick's flux gives `∂c/∂t = D ∂²c/∂x²` at `(t, x)`. -/
theorem fick_second_law_const {D : ℝ} {c : ℝ → ℝ → ℝ} {t x : ℝ}
    (hcont : HasDerivAt (fun s => c s x)
      (-deriv (intrinsicFlux (fun _ => D) (c t)) x) t) :
    HasDerivAt (fun s => c s x) (D * deriv (deriv (c t)) x) t := by
  have h := fick_second_law (D := fun _ _ => D) hcont
  rwa [deriv_const_mul_field] at h

private lemma deriv_intrinsicFlux_const (D : ℝ) (c : ℝ → ℝ) (x : ℝ) :
    deriv (intrinsicFlux (fun _ => D) c) x = -D * deriv (deriv c) x := by
  have hJ : intrinsicFlux (fun _ => D) c = fun y => -D * deriv c y := by
    funext y; simp [intrinsicFlux]
  rw [hJ, deriv_const_mul_field]

/-- CE-06.4 (steady state is affine). For a constant coefficient `D ≠ 0` and a C² profile `c` on
the line, the Fick flux is divergence-free everywhere (`∂J/∂x = 0`, the steady state of the
continuity equation) if and only if `c(x) = a + b x` for some constants `a`, `b`. -/
theorem steady_state_affine_iff {D : ℝ} (hD : D ≠ 0) {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) :
    (∀ x, deriv (intrinsicFlux (fun _ => D) c) x = 0) ↔ ∃ a b : ℝ, ∀ x, c x = a + b * x := by
  constructor
  · intro hss
    have hc1 : Differentiable ℝ c := hc.differentiable (by norm_num)
    have hc2 : Differentiable ℝ (deriv c) := by
      simpa using (hc.iterate_deriv' 1 1).differentiable (by norm_num)
    have hzero : ∀ x, deriv (deriv c) x = 0 := fun x => by
      have := hss x
      rw [deriv_intrinsicFlux_const] at this
      simpa [hD] using this
    set b := deriv c 0
    have hb : ∀ x, deriv c x = b := fun x => is_const_of_deriv_eq_zero hc2 hzero x 0
    have hg : Differentiable ℝ (fun y => c y - b * y) := hc1.sub (by fun_prop)
    have hg' : ∀ x, deriv (fun y => c y - b * y) x = 0 := fun x => by
      rw [deriv_fun_sub (hc1 x) (by fun_prop), hb x]
      simp
    refine ⟨c 0, b, fun x => ?_⟩
    have := is_const_of_deriv_eq_zero hg hg' x 0
    simp only [mul_zero, sub_zero] at this
    linarith
  · rintro ⟨a, b, hab⟩ x
    have hcab : c = fun y => a + b * y := funext hab
    rw [deriv_intrinsicFlux_const, hcab]
    have : deriv (fun y : ℝ => a + b * y) = fun _ => b := by
      funext y
      exact ((hasDerivAt_id y).const_mul b |>.const_add a).deriv.trans (by simp)
    rw [this]
    simp

/-- CE-06.5 (flux through a slab). A profile across the slab `0 ≤ x ≤ L` (`L > 0`) that is
continuous on the closed slab, C² inside it, steady inside it (`∂J/∂x = 0` for the Fick flux with
constant `D`) and has face concentrations `c(0) = c₁`, `c(L) = c₂` carries the flux
`J = D (c₁ − c₂)/L` at every interior point. -/
theorem slab_flux {D L c₁ c₂ : ℝ} {c : ℝ → ℝ} (hL : 0 < L)
    (hcont : ContinuousOn c (Icc 0 L)) (hc : ContDiffOn ℝ 2 c (Ioo 0 L))
    (hss : ∀ x ∈ Ioo 0 L, deriv (intrinsicFlux (fun _ => D) c) x = 0)
    (h0 : c 0 = c₁) (hLc : c L = c₂) :
    ∀ x ∈ Ioo 0 L, intrinsicFlux (fun _ => D) c x = D * (c₁ - c₂) / L := by
  intro x hx
  rcases eq_or_ne D 0 with rfl | hD
  · simp [intrinsicFlux]
  have hdiff : DifferentiableOn ℝ c (Ioo 0 L) := hc.differentiableOn (by norm_num)
  have hd2 : ContDiffOn ℝ 1 (deriv c) (Ioo 0 L) :=
    hc.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hzero : EqOn (deriv (deriv c)) 0 (Ioo 0 L) := fun y hy => by
    have := hss y hy
    rw [deriv_intrinsicFlux_const] at this
    simpa [hD] using this
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hL hcont hdiff
  have hconst : deriv c x = deriv c ξ :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (hd2.differentiableOn (by norm_num)) hzero hx hξ
  rw [intrinsicFlux, hconst, hslope, h0, hLc, sub_zero]
  field_simp
  ring

/-- CE-06.6 (point source, from NE-02). For `D > 0` and `t > 0` the profile
`c(t, x) = M p(x, t)`, with `p` NE-02's diffusion kernel `heatKernel`, satisfies the continuity
equation `∂c/∂t = −∂J/∂x` with Fick's flux `J = −D ∂c/∂x`, and its total amount `∫ c dx` is
`M`. -/
theorem point_source {D M t x : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s => M * heatKernel D s x)
      (-deriv (intrinsicFlux (fun _ => D) (fun y => M * heatKernel D t y)) x) t ∧
    ∫ y, M * heatKernel D t y = M := by
  refine ⟨?_, ?_⟩
  · rw [deriv_intrinsicFlux_const]
    have hk : deriv (fun y => M * heatKernel D t y) = fun y => M * deriv (heatKernel D t) y := by
      funext y; exact deriv_const_mul_field M
    rw [hk, deriv_const_mul_field]
    convert (heatKernel_diffusion_equation hD ht x).2.const_mul M using 1
    ring
  · rw [MeasureTheory.integral_const_mul, heatKernel_integral hD ht, mul_one]

end Coelestis.ChemicalEngineering
