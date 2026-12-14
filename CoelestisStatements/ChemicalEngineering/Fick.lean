import CoelestisStatements.DefectsDiffusion.Darken
import CoelestisStatements.Nonequilibrium.BrownianMotion

/-!
# Fick's laws of diffusion (CE-06)

One species diffuses along one direction `x` with concentration `c(t, x)` (amount per volume)
and diffusion coefficient `D(t, x)`.

**Fick's first law.** The diffusive flux is `J = −D ∂c/∂x`; this is DD-07's `intrinsicFlux D c`
(evaluated at a fixed time). **Continuity.** With no sources or reactions the amount is
conserved: `∂c/∂t + ∂J/∂x = 0`, written here as "`t ↦ c(t, x)` has derivative `−∂J/∂x`".

**Results.**
* CE-06.1 `fick_second_law`: first law plus continuity give Fick's second law
  `∂c/∂t = ∂/∂x (D ∂c/∂x)` at the point `(t, x)`.
* CE-06.2 `fick_second_law_expanded`: when `D(t, ·)` and `∂c/∂x (t, ·)` are differentiable at
  `x`, this is `∂c/∂t = (∂D/∂x)(∂c/∂x) + D ∂²c/∂x²`.
* CE-06.3 `fick_second_law_const`: for a constant coefficient, `∂c/∂t = D ∂²c/∂x²`.
* CE-06.4 `steady_state_affine_iff`: for constant `D ≠ 0` and a C² profile on the whole line, the
  steady state (`∂c/∂t = 0`, i.e. divergence-free flux `∂J/∂x = 0`) holds if and only if the
  profile is affine, `c(x) = a + b x`.
* CE-06.5 `slab_flux`: a steady profile across a slab `0 ≤ x ≤ L` with constant `D`, C² inside
  the slab, continuous up to the faces and with face concentrations `c(0) = c₁`, `c(L) = c₂`
  carries the uniform flux `J = D (c₁ − c₂)/L` at every interior point.
* CE-06.6 `point_source`: an amount `M` released at `x = 0` at `t = 0` spreads as
  `c(t, x) = M p(x, t)`, with `p` NE-02's diffusion kernel `exp(−x²/(4Dt))/√(4πDt)`; for
  `D > 0` and `t > 0` it satisfies the continuity equation with Fick's flux, and its total amount
  is `M`. This is a corollary of NE-02 `heatKernel_diffusion_equation` and
  `heatKernel_integral`, not a new proof.

Assumptions (all explicit hypotheses): one spatial dimension; a single species; Fick's first law
as the constitutive flux; continuity without sources as a hypothesis (CE-06.1–3) or through
`∂J/∂x = 0` (CE-06.4–5). Regularity is stated where it is used: derivatives are taken pointwise
with Mathlib's `deriv`, CE-06.4 assumes `c` is C², CE-06.5 that `c` is C² on the open slab and
continuous on the closed one. `D` may have any sign in CE-06.1–3 and CE-06.5; CE-06.4 needs
`D ≠ 0` (for `D = 0` every profile is steady).

Not covered: diffusion in two or three dimensions (`J = −D ∇c`, `∂c/∂t = ∇·(D∇c)`);
multicomponent (Maxwell–Stefan) diffusion and cross-coefficients; convection and reaction terms;
existence and uniqueness for the initial-value problem; that the point-source solution is the
limit of an initial delta function; error-function solutions of the diffusion couple; the
microscopic origin of `D` (NE-02, DD-05).

Catalogue id: CE-06.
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
  sorry

/-- CE-06.2 (expanded form). If moreover `D(t, ·)` and `∂c/∂x (t, ·)` are differentiable at `x`,
then `∂c/∂t = (∂D/∂x)(∂c/∂x) + D ∂²c/∂x²` at `(t, x)`. -/
theorem fick_second_law_expanded {D c : ℝ → ℝ → ℝ} {t x : ℝ}
    (hD : DifferentiableAt ℝ (D t) x) (hc : DifferentiableAt ℝ (deriv (c t)) x)
    (hcont : HasDerivAt (fun s => c s x) (-deriv (intrinsicFlux (D t) (c t)) x) t) :
    HasDerivAt (fun s => c s x)
      (deriv (D t) x * deriv (c t) x + D t x * deriv (deriv (c t)) x) t := by
  sorry

/-- CE-06.3 (Fick's second law, constant coefficient). With a constant diffusion coefficient `D`,
continuity with Fick's flux gives `∂c/∂t = D ∂²c/∂x²` at `(t, x)`. -/
theorem fick_second_law_const {D : ℝ} {c : ℝ → ℝ → ℝ} {t x : ℝ}
    (hcont : HasDerivAt (fun s => c s x)
      (-deriv (intrinsicFlux (fun _ => D) (c t)) x) t) :
    HasDerivAt (fun s => c s x) (D * deriv (deriv (c t)) x) t := by
  sorry

/-- CE-06.4 (steady state is affine). For a constant coefficient `D ≠ 0` and a C² profile `c` on
the line, the Fick flux is divergence-free everywhere (`∂J/∂x = 0`, the steady state of the
continuity equation) if and only if `c(x) = a + b x` for some constants `a`, `b`. -/
theorem steady_state_affine_iff {D : ℝ} (hD : D ≠ 0) {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) :
    (∀ x, deriv (intrinsicFlux (fun _ => D) c) x = 0) ↔ ∃ a b : ℝ, ∀ x, c x = a + b * x := by
  sorry

/-- CE-06.5 (flux through a slab). A profile across the slab `0 ≤ x ≤ L` (`L > 0`) that is
continuous on the closed slab, C² inside it, steady inside it (`∂J/∂x = 0` for the Fick flux with
constant `D`) and has face concentrations `c(0) = c₁`, `c(L) = c₂` carries the flux
`J = D (c₁ − c₂)/L` at every interior point. -/
theorem slab_flux {D L c₁ c₂ : ℝ} {c : ℝ → ℝ} (hL : 0 < L)
    (hcont : ContinuousOn c (Icc 0 L)) (hc : ContDiffOn ℝ 2 c (Ioo 0 L))
    (hss : ∀ x ∈ Ioo 0 L, deriv (intrinsicFlux (fun _ => D) c) x = 0)
    (h0 : c 0 = c₁) (hLc : c L = c₂) :
    ∀ x ∈ Ioo 0 L, intrinsicFlux (fun _ => D) c x = D * (c₁ - c₂) / L := by
  sorry

/-- CE-06.6 (point source, from NE-02). For `D > 0` and `t > 0` the profile
`c(t, x) = M p(x, t)`, with `p` NE-02's diffusion kernel `heatKernel`, satisfies the continuity
equation `∂c/∂t = −∂J/∂x` with Fick's flux `J = −D ∂c/∂x`, and its total amount `∫ c dx` is
`M`. -/
theorem point_source {D M t x : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s => M * heatKernel D s x)
      (-deriv (intrinsicFlux (fun _ => D) (fun y => M * heatKernel D t y)) x) t ∧
    ∫ y, M * heatKernel D t y = M := by
  sorry

end Coelestis.ChemicalEngineering
