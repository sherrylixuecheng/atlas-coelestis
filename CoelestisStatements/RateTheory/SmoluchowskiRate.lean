import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Smoluchowski diffusion-limited rate constant `k = 4πDR`

Theory: a reactant diffuses with diffusion coefficient `D` around a perfectly absorbing sphere of
radius `R` in three dimensions. In the steady state with spherical symmetry the concentration
`c(r)` obeys the radial Laplace equation `(r² c′(r))′ = 0` for `r > R`, with the absorbing
condition `c(R) = 0` and bulk value `c(r) → c∞` as `r → ∞`. The unique solution is
`c(r) = c∞ (1 − R/r)`, and the total inward flux `4π r² D c′(r)` through every sphere `r > R` equals
`4π D R c∞`. Dividing by the bulk concentration gives the Smoluchowski rate constant `k = 4πDR`.

Setting and assumptions (explicit hypotheses below):
* `R > 0` is the encounter (absorption) radius; `D > 0` is the diffusion coefficient. For two
  diffusing spheres the usual reading is relative diffusion, `D = D_A + D_B`, `R = R_A + R_B`;
  this identification is interpretation and is not proved here.
* `c` is differentiable on `(R, ∞)` and `r ↦ r² c′(r)` has derivative `0` there (the radial form of
  `∇²c = 0` for a spherically symmetric field).
* `c` is right-continuous at `R` with `c(R) = 0` (perfect absorption) and `c(r) → c∞` at infinity.

Version: steady state, single absorbing sphere, radial ordinary differential equation. The
reduction of the three-dimensional Laplace equation to its radial form is not part of the claim.

Not covered: the transient Smoluchowski rate `4πDR (1 + R/√(πDt))`; partially absorbing
(Collins–Kimball) boundaries; the Debye factor for a radial interaction potential (a natural
follow-up proposition); conversion to molar units by Avogadro's constant; the derivation of the
radial equation from `∇²c = 0` in `ℝ³`.

Catalogue id: not yet assigned (canon batch B, direction 17). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Filter Topology

/-- Smoluchowski steady profile `c(r) = c∞ (1 − R/r)` around an absorbing sphere of radius `R`. -/
noncomputable def smoluchowskiProfile (cInf R r : ℝ) : ℝ :=
  cInf * (1 - R / r)

/-- Smoluchowski diffusion-limited rate constant `k = 4π D R`. -/
noncomputable def smoluchowskiRate (D R : ℝ) : ℝ :=
  4 * Real.pi * D * R

/-- Total inward diffusive flux `4π r² D c′(r)` of a radial profile `c` through the sphere of
radius `r`. -/
noncomputable def radialInwardFlux (D : ℝ) (c : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2 * D * deriv c r

/-- The profile solves the radial Laplace equation `(r² c′)′ = 0` at every `r > 0`. -/
theorem smoluchowskiProfile_radialLaplace (cInf R r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => s ^ 2 * deriv (smoluchowskiProfile cInf R) s) 0 r := by
  sorry

/-- The profile vanishes on the absorbing sphere and tends to the bulk value at infinity. -/
theorem smoluchowskiProfile_boundary (cInf R : ℝ) (hR : 0 < R) :
    smoluchowskiProfile cInf R R = 0 ∧
      Tendsto (smoluchowskiProfile cInf R) atTop (𝓝 cInf) := by
  sorry

/-- **Uniqueness.** Every solution of the absorbing-sphere boundary-value problem on `[R, ∞)` is
the Smoluchowski profile. -/
theorem smoluchowski_unique (cInf R : ℝ) (c : ℝ → ℝ) (hR : 0 < R)
    (hDiff : DifferentiableOn ℝ c (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * deriv c s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R)
    (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ici R, c r = smoluchowskiProfile cInf R r := by
  sorry

/-- **Smoluchowski rate.** For every solution of the absorbing-sphere problem the inward flux
through each sphere `r > R` equals `k c∞` with `k = 4πDR`. The hypothesis `hD` is the physical
sign of the diffusion coefficient; the identity itself does not use it. -/
theorem smoluchowski_flux (D cInf R : ℝ) (c : ℝ → ℝ) (hD : 0 < D) (hR : 0 < R)
    (hDiff : DifferentiableOn ℝ c (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * deriv c s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R)
    (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ioi R, radialInwardFlux D c r = smoluchowskiRate D R * cInf := by
  sorry

end Coelestis.RateTheory
