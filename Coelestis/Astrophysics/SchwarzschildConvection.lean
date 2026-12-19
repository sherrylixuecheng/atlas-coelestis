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

**Proof sketch.** At `z0` the parcel and ambient densities agree, so `b(z0) = 0`; the
quotient and `rpow` chain rules give `b'(z0) = g (ρ' − ρ P'/(γP))/ρ = −N²`. Differentiating
the ideal-gas law gives `P'/P = ρ'/ρ + T'/T`, and hydrostatics gives `P'/P = −ρg/P`; algebra
yields AC-28.3, whose positive prefactor gives AC-28.4. A nonzero derivative at a zero fixes
the sign of `b(z)/(z − z0)` near `z0` (slope limit), giving AC-28.5 and AC-28.6.

**Not covered.** The marginal case `∇ = ∇_ad` (decided by higher-order terms); composition
gradients (Ledoux criterion); radiative or thermal diffusion of the parcel (it is exactly
adiabatic); the parcel's equation of motion as an ODE and the oscillation at frequency `N`;
non-ideal equations of state and variable `γ`; rotation and magnetic fields; mixing-length
theory and convective flux. Hydrostatic equilibrium is assumed at `z0` only.

Local proof author: Claude Opus 5.5 medium.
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

/-- If `f x = 0` and `f'(x) < 0`, then `f z (z − x) < 0` for `z ≠ x` near `x`. -/
theorem eventually_mul_sub_neg_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hzero : f x = 0) (hd : d < 0) :
    ∀ᶠ z in 𝓝[≠] x, f z * (z - x) < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (gt_mem_nhds hd)
  filter_upwards [hs, self_mem_nhdsWithin] with z hz hzx
  rw [slope_def_field, hzero, sub_zero] at hz
  have hsub : z - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzx)
  have hsq : 0 < (z - x) * (z - x) := mul_self_pos.mpr hsub
  have heq : f z * (z - x) = f z / (z - x) * ((z - x) * (z - x)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hsub]; ring
  rw [heq]
  exact mul_neg_of_neg_of_pos hz hsq

/-- If `f x = 0` and `f'(x) > 0`, then `f z (z − x) > 0` for `z ≠ x` near `x`. -/
theorem eventually_mul_sub_pos_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hzero : f x = 0) (hd : 0 < d) :
    ∀ᶠ z in 𝓝[≠] x, 0 < f z * (z - x) := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (lt_mem_nhds hd)
  filter_upwards [hs, self_mem_nhdsWithin] with z hz hzx
  rw [slope_def_field, hzero, sub_zero] at hz
  have hsub : z - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzx)
  have hsq : 0 < (z - x) * (z - x) := mul_self_pos.mpr hsub
  have heq : f z * (z - x) = f z / (z - x) * ((z - x) * (z - x)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hsub]; ring
  rw [heq]
  exact mul_pos hz hsq

/-- AC-28.1: the displaced parcel stays on the adiabat `P / ρ^γ = const`. -/
theorem parcelDensity_adiabat {γ : ℝ} {P ρ : ℝ → ℝ} {z0 z : ℝ}
    (hγ : 0 < γ) (hP0 : 0 < P z0) (hρ0 : 0 < ρ z0) (hPz : 0 < P z) :
    P z / parcelDensity γ P ρ z0 z ^ γ = P z0 / ρ z0 ^ γ := by
  have hx : 0 ≤ P z / P z0 := (div_pos hPz hP0).le
  have hpow : ((P z / P z0) ^ (1 / γ)) ^ γ = P z / P z0 := by
    rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  have hA : 0 < ρ z0 ^ γ := Real.rpow_pos_of_pos hρ0 γ
  have hP0ne : P z0 ≠ 0 := hP0.ne'
  unfold parcelDensity
  rw [Real.mul_rpow hρ0.le (Real.rpow_nonneg hx _), hpow]
  rw [div_eq_div_iff (mul_pos hA (div_pos hPz hP0)).ne' hA.ne']
  field_simp <;> ring

/-- AC-28.2: the buoyancy vanishes at the starting height and its height derivative
there is `−N²`. -/
theorem buoyancy_hasDerivAt {g γ : ℝ} {P ρ : ℝ → ℝ} {z0 P' ρ' : ℝ}
    (hγ : 0 < γ) (hP0 : 0 < P z0) (hρ0 : 0 < ρ z0)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) :
    buoyancyAccel g γ P ρ z0 z0 = 0 ∧
      HasDerivAt (buoyancyAccel g γ P ρ z0)
        (-bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ') z0 := by
  have hγne : γ ≠ 0 := hγ.ne'
  have hPne : P z0 ≠ 0 := hP0.ne'
  have hρne : ρ z0 ≠ 0 := hρ0.ne'
  refine ⟨?_, ?_⟩
  · simp [buoyancyAccel, parcelDensity, div_self hPne]
  · have hpd : HasDerivAt (fun z => ρ z0 * (P z / P z0) ^ (1 / γ))
        (ρ z0 * (P' / P z0 * (1 / γ))) z0 := by
      have h := ((hP.div_const (P z0)).rpow_const (p := 1 / γ)
        (Or.inl (by rw [div_self hPne]; exact one_ne_zero))).const_mul (ρ z0)
      refine h.congr_deriv ?_
      simp only [div_self hPne, Real.one_rpow, mul_one]
    have hnum : HasDerivAt (fun z => g * (ρ z - ρ z0 * (P z / P z0) ^ (1 / γ)))
        (g * (ρ' - ρ z0 * (P' / P z0 * (1 / γ)))) z0 :=
      (hρ.sub hpd).const_mul g
    have hx : ρ z0 * (P z0 / P z0) ^ (1 / γ) ≠ 0 := by
      simp only [div_self hPne, Real.one_rpow, mul_one]
      exact hρne
    have hq := hnum.fun_div hpd hx
    show HasDerivAt (fun z => g * (ρ z - ρ z0 * (P z / P z0) ^ (1 / γ)) /
        (ρ z0 * (P z / P z0) ^ (1 / γ))) _ z0
    refine hq.congr_deriv ?_
    simp only [div_self hPne, Real.one_rpow, mul_one, sub_self, mul_zero, zero_mul,
      sub_zero]
    unfold bruntVaisalaSq
    field_simp <;> ring

/-- AC-28.3: for a hydrostatic ideal gas, `N² = (g² ρ / P) (∇_ad − ∇)`. -/
theorem bruntVaisalaSq_eq_nabla {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g)) :
    bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ' =
      g ^ 2 * ρ z0 / P z0 * (nablaAd γ - logTempGradient (T z0) T' (P z0) P') := by
  have hγne : γ ≠ 0 := hγ.ne'
  have hgne : g ≠ 0 := hg.ne'
  have hRne : Rs ≠ 0 := hRs.ne'
  have hρne : ρ z0 ≠ 0 := hρ0.ne'
  have hTne : T z0 ≠ 0 := hT0.ne'
  have hP2 : HasDerivAt P (Rs * ρ' * T z0 + Rs * ρ z0 * T') z0 := by
    have h := (hρ.const_mul Rs).mul hT
    have hfun : P = (fun y => Rs * ρ y) * T := by
      funext z
      exact hIdeal z
    rw [hfun]
    exact h
  have hPder : P' = Rs * ρ' * T z0 + Rs * ρ z0 * T' := hP.unique hP2
  have hρ' : ρ' = (-(ρ z0 * g) - Rs * ρ z0 * T') / (Rs * T z0) := by
    rw [eq_div_iff (mul_ne_zero hRne hTne)]
    linear_combination hHydrostatic - hPder
  rw [hρ', hHydrostatic, hIdeal z0]
  unfold bruntVaisalaSq nablaAd logTempGradient
  field_simp <;> ring

/-- AC-28.4: Schwarzschild criterion, `N² > 0 ↔ ∇ < ∇_ad`. -/
theorem schwarzschild_criterion {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g)) :
    0 < bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ' ↔
      logTempGradient (T z0) T' (P z0) P' < nablaAd γ := by
  have hP0 : 0 < P z0 := by
    rw [hIdeal z0]
    exact mul_pos (mul_pos hRs hρ0) hT0
  have hc : 0 < g ^ 2 * ρ z0 / P z0 := div_pos (mul_pos (pow_pos hg 2) hρ0) hP0
  rw [bruntVaisalaSq_eq_nabla hγ hg hRs hρ0 hT0 hIdeal hP hρ hT hHydrostatic,
    mul_pos_iff_of_pos_left hc, sub_pos]

/-- AC-28.5: if `∇ < ∇_ad`, buoyancy opposes every small nonzero displacement. -/
theorem convective_stable_restoring {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g))
    (hStable : logTempGradient (T z0) T' (P z0) P' < nablaAd γ) :
    ∀ᶠ z in 𝓝[≠] z0, buoyancyAccel g γ P ρ z0 z * (z - z0) < 0 := by
  have hP0 : 0 < P z0 := by
    rw [hIdeal z0]
    exact mul_pos (mul_pos hRs hρ0) hT0
  obtain ⟨hzero, hderiv⟩ := buoyancy_hasDerivAt (g := g) hγ hP0 hρ0 hP hρ
  have hN := (schwarzschild_criterion hγ hg hRs hρ0 hT0 hIdeal hP hρ hT hHydrostatic).mpr
    hStable
  exact eventually_mul_sub_neg_of_hasDerivAt hderiv hzero (by linarith)

/-- AC-28.6: if `∇ > ∇_ad`, buoyancy amplifies every small nonzero displacement. -/
theorem convective_unstable_runaway {g γ Rs : ℝ} {P ρ T : ℝ → ℝ} {z0 P' ρ' T' : ℝ}
    (hγ : 0 < γ) (hg : 0 < g) (hRs : 0 < Rs) (hρ0 : 0 < ρ z0) (hT0 : 0 < T z0)
    (hIdeal : ∀ z, P z = Rs * ρ z * T z)
    (hP : HasDerivAt P P' z0) (hρ : HasDerivAt ρ ρ' z0) (hT : HasDerivAt T T' z0)
    (hHydrostatic : P' = -(ρ z0 * g))
    (hUnstable : nablaAd γ < logTempGradient (T z0) T' (P z0) P') :
    ∀ᶠ z in 𝓝[≠] z0, 0 < buoyancyAccel g γ P ρ z0 z * (z - z0) := by
  have hP0 : 0 < P z0 := by
    rw [hIdeal z0]
    exact mul_pos (mul_pos hRs hρ0) hT0
  obtain ⟨hzero, hderiv⟩ := buoyancy_hasDerivAt (g := g) hγ hP0 hρ0 hP hρ
  have hc : 0 < g ^ 2 * ρ z0 / P z0 := div_pos (mul_pos (pow_pos hg 2) hρ0) hP0
  have hN : bruntVaisalaSq g γ (P z0) P' (ρ z0) ρ' < 0 := by
    rw [bruntVaisalaSq_eq_nabla hγ hg hRs hρ0 hT0 hIdeal hP hρ hT hHydrostatic]
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hUnstable)
  exact eventually_mul_sub_pos_of_hasDerivAt hderiv hzero (by linarith)

end Coelestis.Astrophysics
