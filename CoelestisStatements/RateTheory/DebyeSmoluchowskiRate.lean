import CoelestisStatements.RateTheory.SmoluchowskiRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Debye factor in the Smoluchowski diffusion-limited rate

Theory: a reactant diffuses with coefficient `D` around a perfectly absorbing sphere of radius `R`
while it feels a spherically symmetric interaction potential `U(r)` (in units where `β = 1/k_BT`
multiplies it). The Smoluchowski flux is `J = −D e^{−βU} ∇(e^{βU} c)`, so in a radial steady state
the total inward flux `4π r² D e^{−βU(r)} (e^{βU} c)′(r)` is independent of `r`:
`(r² D e^{−βU} (e^{βU} c)′)′ = 0` on `r > R`. With `c(R) = 0`, `c(r) → c∞` and `U(r) → 0` at
infinity, the unique solution is

  `c(r) = c∞ e^{−βU(r)} (1 − I(r)/I(R))`,  `I(r) = ∫_r^∞ e^{βU(s)}/s² ds`,

and the inward flux through every sphere `r > R` is `k c∞` with the Debye rate constant
`k = 4πD / ∫_R^∞ e^{βU(r)}/r² dr`. For `U = 0` the integral is `1/R` and `k = 4πDR`, the Smoluchowski rate.

Setting and assumptions (explicit hypotheses below):
* `D > 0`, `R > 0`; `β` is any real number and `U : ℝ → ℝ` is the radial potential.
* `hU`: `U` is continuous on `[R, ∞)`; `hUinf`: `U(r) → 0` as `r → ∞` (the bulk is
  interaction-free, so `c∞` is the bulk concentration).
* `hInt`: `e^{βU(r)}/r²` is integrable on `(R, ∞)`. This is a hypothesis, not derived from a decay
  rate of `U`.
* The profile `c` enters only through the Boltzmann-transformed variable `y = e^{βU} c`:
  `hDiff`: `y` is differentiable on `(R, ∞)`; `hRadial`: `r ↦ r² D e^{−βU(r)} y′(r)` has derivative
  `0` there. No differentiability of `U` or of `c` itself is assumed.
* `hCont`: `c` is right-continuous at `R` with `hAbsorb`: `c(R) = 0`; `hBulk`: `c(r) → c∞`.

Version: steady state, single perfectly absorbing sphere, radial ordinary differential equation in
the Boltzmann-transformed (flux) form. The steady profile is both constructed explicitly
(`debyeProfile`, shown to satisfy the equation and the boundary conditions) and shown to be the
only solution. When `U` and `c` are differentiable the flux is the usual
`4π r² D (c′ + β U′ c)` (`debyeInwardFlux_eq_drift`).

Proof sketch: the hypothesis makes `K = r² D e^{−βU} y′` constant, so `y′ = (K/D) e^{βU}/r²`;
the tail integral `I` has derivative `−e^{βU}/r²` (fundamental theorem of calculus on `(R, r)`),
so `y + (K/D) I` is a constant `A`. The tail `I(r) → 0` at infinity gives `A = c∞`, and continuity
of `I` and `y` at `R` with `y(R) = 0` gives `K/D = c∞/I(R)`; `I(R) > 0` because the integrand is
positive on a set of infinite measure. The flux is `4πK`.

Not covered: the three-dimensional reduction to radial form; existence of the improper integral
for a specific potential (for example the screened or bare Coulomb potential, where the closed form
`k = 4πD R_c / (e^{R_c/R} − 1)` with Onsager length `R_c` is not derived here); partially absorbing
boundaries; transient rates; hydrodynamic interactions; molar units. Source to be checked: the
customary attribution is to Debye's paper on reaction rates in ionic solutions.

Catalogue id: RT-16 (generalizes the Smoluchowski rate). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Filter Topology MeasureTheory

/-- Boltzmann-weighted radial integrand `e^{βU(r)}/r²`. -/
noncomputable def debyeWeight (β : ℝ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (β * U r) / r ^ 2

/-- Tail integral `I(r) = ∫_r^∞ e^{βU(s)}/s² ds` (a Bochner set integral over `(r, ∞)`). -/
noncomputable def debyeTail (β : ℝ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Set.Ioi r, debyeWeight β U s

/-- Debye–Smoluchowski rate constant `k = 4πD / ∫_R^∞ e^{βU(r)}/r² dr`. -/
noncomputable def debyeRate (D β : ℝ) (U : ℝ → ℝ) (R : ℝ) : ℝ :=
  4 * Real.pi * D / debyeTail β U R

/-- Steady profile `c(r) = c∞ e^{−βU(r)} (1 − I(r)/I(R))` around an absorbing sphere of radius `R`. -/
noncomputable def debyeProfile (cInf β : ℝ) (U : ℝ → ℝ) (R r : ℝ) : ℝ :=
  cInf * Real.exp (-(β * U r)) * (1 - debyeTail β U r / debyeTail β U R)

/-- Total inward Smoluchowski flux `4π r² D e^{−βU(r)} (e^{βU} c)′(r)` through the sphere of
radius `r`. -/
noncomputable def debyeInwardFlux (D β : ℝ) (U c : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * (r ^ 2 * D * Real.exp (-(β * U r)) *
    deriv (fun s => Real.exp (β * U s) * c s) r)

/-- The tail integral is positive. -/
theorem debyeTail_pos (β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) : 0 < debyeTail β U R := by
  sorry

/-- The tail integral has derivative `−e^{βU(r)}/r²` at every `r > R`. -/
theorem debyeTail_hasDerivAt (β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    ∀ r ∈ Set.Ioi R, HasDerivAt (debyeTail β U) (-debyeWeight β U r) r := by
  sorry

/-- The tail integral is right-continuous at `R`. -/
theorem debyeTail_continuousWithinAt (β : ℝ) (U : ℝ → ℝ) {R : ℝ}
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    ContinuousWithinAt (debyeTail β U) (Set.Ici R) R := by
  sorry

/-- The tail integral tends to `0` at infinity. -/
theorem debyeTail_tendsto_zero (β : ℝ) (U : ℝ → ℝ) {R : ℝ}
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    Tendsto (debyeTail β U) atTop (𝓝 0) := by
  sorry

/-- **Existence (equation).** The Debye profile has a differentiable Boltzmann transform on
`(R, ∞)` and constant radial flux `r² D e^{−βU} (e^{βU} c)′ = D c∞ / I(R)` there. -/
theorem debyeProfile_radial (D cInf β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    DifferentiableOn ℝ (fun s => Real.exp (β * U s) * debyeProfile cInf β U R s) (Set.Ioi R) ∧
      ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
        deriv (fun t => Real.exp (β * U t) * debyeProfile cInf β U R t) s) 0 r := by
  sorry

/-- **Existence (boundary conditions).** The Debye profile is right-continuous at `R`, vanishes
there and tends to `c∞` at infinity. -/
theorem debyeProfile_boundary (cInf β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0)) :
    ContinuousWithinAt (debyeProfile cInf β U R) (Set.Ici R) R ∧
      debyeProfile cInf β U R R = 0 ∧
      Tendsto (debyeProfile cInf β U R) atTop (𝓝 cInf) := by
  sorry

/-- **Uniqueness.** Every solution of the absorbing-sphere problem with potential `U` is the Debye
profile on `[R, ∞)`. -/
theorem debye_unique (D cInf β : ℝ) (U c : ℝ → ℝ) {R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0))
    (hDiff : DifferentiableOn ℝ (fun s => Real.exp (β * U s) * c s) (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
      deriv (fun t => Real.exp (β * U t) * c t) s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R) (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ici R, c r = debyeProfile cInf β U R r := by
  sorry

/-- **Debye–Smoluchowski rate.** For every solution of the absorbing-sphere problem with
potential `U` the inward flux through each sphere `r > R` is `k c∞` with
`k = 4πD / ∫_R^∞ e^{βU(r)}/r² dr`. -/
theorem debye_flux (D cInf β : ℝ) (U c : ℝ → ℝ) {R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0))
    (hDiff : DifferentiableOn ℝ (fun s => Real.exp (β * U s) * c s) (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
      deriv (fun t => Real.exp (β * U t) * c t) s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R) (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ioi R, debyeInwardFlux D β U c r = debyeRate D β U R * cInf := by
  sorry

/-- When `U` and `c` are differentiable, the flux is the drift–diffusion form
`4π r² D (c′ + β U′ c)`. -/
theorem debyeInwardFlux_eq_drift (D β : ℝ) (U c : ℝ → ℝ) (r : ℝ)
    (hUd : DifferentiableAt ℝ U r) (hcd : DifferentiableAt ℝ c r) :
    debyeInwardFlux D β U c r =
      4 * Real.pi * r ^ 2 * D * (deriv c r + β * deriv U r * c r) := by
  sorry

/-- With no interaction the integrand `1/r²` is integrable on `(R, ∞)` for `R > 0`. -/
theorem integrableOn_debyeWeight_zero (β : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (debyeWeight β (fun _ => 0)) (Set.Ioi R) := by
  sorry

/-- With no interaction the tail integral is `∫_r^∞ ds/s² = 1/r`. -/
theorem debyeTail_zero_potential (β : ℝ) {r : ℝ} (hr : 0 < r) :
    debyeTail β (fun _ => 0) r = 1 / r := by
  sorry

/-- **Smoluchowski limit (rate).** For `U = 0` the Debye rate is `4πDR`. -/
theorem debyeRate_zero_potential (D β : ℝ) {R : ℝ} (hR : 0 < R) :
    debyeRate D β (fun _ => 0) R = smoluchowskiRate D R := by
  sorry

/-- **Smoluchowski limit (profile).** For `U = 0` the Debye profile is `c∞ (1 − R/r)`. -/
theorem debyeProfile_zero_potential (cInf β : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    debyeProfile cInf β (fun _ => 0) R r = smoluchowskiProfile cInf R r := by
  sorry

/-- **Smoluchowski limit (flux).** For `U = 0` the flux is `4π r² D c′(r)`. -/
theorem debyeInwardFlux_zero_potential (D β : ℝ) (c : ℝ → ℝ) (r : ℝ) :
    debyeInwardFlux D β (fun _ => 0) c r = radialInwardFlux D c r := by
  sorry

end Coelestis.RateTheory
