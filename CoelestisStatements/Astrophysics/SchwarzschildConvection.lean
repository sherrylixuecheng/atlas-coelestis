import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# AC-28 · Schwarzschild criterion for convective stability

**Setting.** A plane-parallel layer with height `z` increasing upward and uniform
gravitational acceleration `g > 0` pointing down. The background has pressure `P(z)`,
density `ρ(z)` and temperature `T(z)`. Hypotheses, all explicit:

* ideal gas of uniform composition: `P z = Rs * ρ z * T z` for all `z`, with a constant
  specific gas constant `Rs > 0` (`hIdeal`);
* hydrostatic equilibrium at the reference height `z0`: `P'(z0) = −ρ(z0) g` (`hHydrostatic`);
* `P`, `ρ`, `T` differentiable at `z0`, with `ρ(z0) > 0`, `T(z0) > 0`;
* adiabatic index `γ > 0` constant (physically `γ > 1`).

**Parcel.** A parcel starting at `z0` with the ambient state moves to height `z`
adiabatically, `P ρ^(−γ) = const`, and stays in pressure equilibrium with its
surroundings, so its density is `parcelDensity = ρ(z0) (P(z)/P(z0))^(1/γ)`
(AC-28.1 checks that it lies on the adiabat). The net vertical force per unit mass on it
is the buoyancy `b(z) = g (ρ(z) − ρ_parcel(z)) / ρ_parcel(z)`.

**Results.**
* AC-28.1 `parcelDensity_adiabat`: the parcel keeps `P / ρ^γ` fixed.
* AC-28.2 `buoyancy_hasDerivAt`: `b(z0) = 0` and `b'(z0) = −N²` with the Brunt–Väisälä
  frequency squared `N² = g (P'/(γP) − ρ'/ρ)` (linearised buoyancy `b ≈ −N² δz`).
* AC-28.3 `bruntVaisalaSq_eq_nabla`: for the ideal gas in hydrostatic equilibrium,
  `N² = (g² ρ / P) (∇_ad − ∇)` with `∇ = dlnT/dlnP` and `∇_ad = (γ − 1)/γ`.
* AC-28.4 `schwarzschild_criterion`: `N² > 0 ↔ ∇ < ∇_ad`.
* AC-28.5 `convective_stable_restoring`: if `∇ < ∇_ad`, then for every small nonzero
  displacement the buoyancy opposes it: `b(z) (z − z0) < 0` eventually in `𝓝[≠] z0`.
* AC-28.6 `convective_unstable_runaway`: if `∇ > ∇_ad`, the buoyancy pushes the parcel
  further away: `b(z) (z − z0) > 0` eventually in `𝓝[≠] z0`.

**Not covered.** The marginal case `∇ = ∇_ad` (decided by higher-order terms); composition
gradients (Ledoux criterion); radiative or thermal diffusion of the parcel (it is exactly
adiabatic); the parcel's equation of motion as an ODE and the oscillation at frequency `N`;
non-ideal equations of state and variable `γ`; rotation and magnetic fields; mixing-length
theory and convective flux. Hydrostatic equilibrium is assumed at `z0` only.

Statements only; proofs are in `Coelestis.Astrophysics.SchwarzschildConvection`.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Astrophysics

/-- Density of a parcel moved adiabatically (`P ρ^(−γ)` fixed) from `z0` to height `z`
in pressure equilibrium with the ambient pressure `P z`. -/
noncomputable def parcelDensity (γ : ℝ) (P ρ : ℝ → ℝ) (z0 z : ℝ) : ℝ :=
  ρ z0 * (P z / P z0) ^ (1 / γ)

/-- Buoyancy acceleration (upward positive) of the parcel at height `z`:
`g (ρ_ambient − ρ_parcel) / ρ_parcel`. -/
noncomputable def buoyancyAccel (g γ : ℝ) (P ρ : ℝ → ℝ) (z0 z : ℝ) : ℝ :=
  g * (ρ z - parcelDensity γ P ρ z0 z) / parcelDensity γ P ρ z0 z

/-- Brunt–Väisälä frequency squared `N² = g (P'/(γ P) − ρ'/ρ)` from the local
pressure `P0`, density `ρ0` and their height derivatives `P'`, `ρ'`. -/
noncomputable def bruntVaisalaSq (g γ P0 P' ρ0 ρ' : ℝ) : ℝ :=
  g * (P' / (γ * P0) - ρ' / ρ0)

/-- Adiabatic temperature gradient `∇_ad = (γ − 1)/γ` of an ideal gas. -/
noncomputable def nablaAd (γ : ℝ) : ℝ := (γ - 1) / γ

/-- Actual temperature gradient `∇ = dlnT/dlnP = (T'/T)/(P'/P)`. -/
noncomputable def logTempGradient (T0 T' P0 P' : ℝ) : ℝ := (T' / T0) / (P' / P0)

/-- Formalization result · A negative derivative gives a locally negative signed increment product. -/
theorem eventually_mul_sub_neg_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hzero : f x = 0) (hd : d < 0) :
    ∀ᶠ z in 𝓝[≠] x, f z * (z - x) < 0 := by
  sorry

/-- Formalization result · A positive derivative gives a locally positive signed increment product. -/
theorem eventually_mul_sub_pos_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hzero : f x = 0) (hd : 0 < d) :
    ∀ᶠ z in 𝓝[≠] x, 0 < f z * (z - x) := by
  sorry

/-- AC-28.1: the displaced parcel stays on the adiabat `P / ρ^γ = const`. -/
theorem parcelDensity_adiabat {γ : ℝ} {P ρ : ℝ → ℝ} {z0 z : ℝ}
    (hγ : 0 < γ) (hP0 : 0 < P z0) (hρ0 : 0 < ρ z0) (hPz : 0 < P z) :
    P z / parcelDensity γ P ρ z0 z ^ γ = P z0 / ρ z0 ^ γ := by
  sorry

/-- AC-28.2: the buoyancy vanishes at the starting height and its height derivative
there is `−N²`. -/
theorem buoyancy_hasDerivAt {g γ : ℝ} {P ρ : ℝ → ℝ} {z0 P' ρ' : ℝ}
    (hγ : 0 < γ) (hP0 : 0 < P z0) (hρ0 : 0 < ρ z0)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) :
    buoyancyAccel g γ P ρ z0 z0 = 0 ∧
      HasDerivAt (buoyancyAccel g γ P ρ z0)
        (-bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ') z0 := by
  sorry

/-- AC-28.3: for a hydrostatic ideal gas, `N² = (g² ρ / P) (∇_ad − ∇)`. -/
theorem bruntVaisalaSq_eq_nabla {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g)) :
    bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ' =
      g ^ 2 * ρ z0 / P z0 * (nablaAd γ - logTempGradient (T z0) T' (P z0) P') := by
  sorry

/-- AC-28.4: Schwarzschild criterion, `N² > 0 ↔ ∇ < ∇_ad`. -/
theorem schwarzschild_criterion {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g)) :
    0 < bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ' ↔
      logTempGradient (T z0) T' (P z0) P' < nablaAd γ := by
  sorry

/-- AC-28.5: if `∇ < ∇_ad`, buoyancy opposes every small nonzero displacement. -/
theorem convective_stable_restoring {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g))
    (hStable : logTempGradient (T z0) T' (P z0) P' < nablaAd γ) :
    ∀ᶠ z in 𝓝[≠] z0, buoyancyAccel g γ P ρ z0 z * (z - z0) < 0 := by
  sorry

/-- AC-28.6: if `∇ > ∇_ad`, buoyancy amplifies every small nonzero displacement. -/
theorem convective_unstable_runaway {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g))
    (hUnstable : nablaAd γ < logTempGradient (T z0) T' (P z0) P') :
    ∀ᶠ z in 𝓝[≠] z0, 0 < buoyancyAccel g γ P ρ z0 z * (z - z0) := by
  sorry

end Coelestis.Astrophysics
