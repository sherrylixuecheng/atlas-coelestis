import Coelestis.Microstructure.CobleGrainMassBalance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MK-18 · Coble creep: boundary concentrations from face equilibrium, steadiness from conservation

**Theory.** MK-18.2 (`coble_strain_rate`) and its mass-balance form
(`coble_strain_rate_single_channel`) take three inputs about the vacancy field along the
grain-boundary path as hypotheses: the steady diffusion equation `c'' = 0` on `(0, d)` and the
Boltzmann boundary values `c(0) = c₀ exp(σΩ/kT)`, `c(d) = c₀ exp(−σΩ/kT)`. This module derives
them from more basic laws:

* **Steadiness.** The vacancy field `n(t, x)` obeys the one-dimensional continuity equation
  `∂ₜ n = −∂ₓ j` (conservation of vacancies, no sources on the open path), Fick's first law
  `j = −D_gb,v ∂ₓ n`, and is stationary at the instant `t₀` (`∂ₜ n = 0`). With `D_gb,v > 0`
  this gives `∂ₓ² n = 0` on `(0, d)`.
* **Boundary values.** A face under normal stress `s` (tension positive) is an ideal vacancy
  source or sink. The vacancy chemical potential there, relative to the unstressed lattice, is
  `μ = kT ln(c / c₀) − s Ω` (forming a vacancy at the face does the work `s Ω` against the
  normal stress); local equilibrium with the face sets `μ = 0`, so `c = c₀ exp(sΩ/kT)`. The
  tensile face carries `s = σ`, the compressive face `s = −σ`.

**Setting.** As in `coble_strain_rate_single_channel`: a plane prismatic grain, equiaxed at `t₀`
(`ℓ = w = d`), whose tensile faces plate the atoms carried by one grain-boundary channel of
cross-section `δ × L`; the channel is the one-dimensional path `[0, d]`. Positive concentrations
at the faces (needed for the logarithm), `c₀ > 0` and `D_gb,v > 0`.

**What is derived.**
* `vacancy_face_concentration`: local equilibrium `kT ln(c/c₀) − sΩ = 0` gives `c = c₀ exp(sΩ/kT)`.
* `steady_of_continuity_fick`: continuity, Fick's first law and stationarity give `c'' = 0`.
* `coble_strain_rate_of_face_equilibrium`: the three conclusions of MK-18.2 for the elongation
  rate `ℓ'/ℓ`, with neither the strain-rate conversion, nor the steady diffusion equation, nor
  the Boltzmann boundary values as hypotheses.

**Version.** One-dimensional boundary path of length `d`, one channel, plane prismatic grain,
uniform plating, small strain at the equiaxed instant. This is not Coble's three-dimensional
grain: the prefactor `2` is that of this geometry, not Coble's.

**Not covered.** The three-dimensional grain network, the channel count and Coble's numerical
prefactor, the derivation of `μ = kT ln(c/c₀) − sΩ` from a vacancy free-energy model,
interface-reaction control (faces that are not ideal sources and sinks), grain-boundary sliding,
and transient diffusion.

Catalogue id: MK-18 (proposed MK-18.3). Statement and proof written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Microstructure

/-- **Vacancy concentration at a stressed face.** If the vacancy chemical potential
`kT ln(c / c₀) − s Ω` at a face under normal stress `s` vanishes (local equilibrium with the face
as an ideal source or sink) and `c, c₀ > 0`, then `c = c₀ exp(sΩ/kT)`. -/
theorem vacancy_face_concentration (c c₀ s Ω kT : ℝ) (hkT : 0 < kT) (hc₀ : 0 < c₀)
    (hc : 0 < c) (hEquil : kT * Real.log (c / c₀) - s * Ω = 0) :
    c = c₀ * Real.exp (s * Ω / kT) := by
  have hLog : Real.log (c / c₀) = s * Ω / kT := by
    rw [eq_div_iff hkT.ne']
    linear_combination hEquil
  have hRatio : c / c₀ = Real.exp (s * Ω / kT) := by
    rw [← hLog, Real.exp_log (div_pos hc hc₀)]
  rw [← hRatio]
  field_simp

/-- **Steady diffusion from conservation.** If the vacancy field `n(t, x)` satisfies the
continuity equation `∂ₜ n = −∂ₓ j` and is stationary (`∂ₜ n = 0`) at `t₀` on `(0, d)`, and the
flux is Fick's `j = −D ∂ₓ n(t₀, ·)` with `D ≠ 0`, then `∂ₓ² n(t₀, ·) = 0` on `(0, d)`. -/
theorem steady_of_continuity_fick (n : ℝ → ℝ → ℝ) (j : ℝ → ℝ) (D d t₀ : ℝ) (hD : D ≠ 0)
    (hDiff2 : Differentiable ℝ (deriv (n t₀)))
    (hFick : ∀ x, j x = -D * deriv (n t₀) x)
    (hContinuity : ∀ x ∈ Ioo 0 d, HasDerivAt (fun t => n t x) (-deriv j x) t₀)
    (hStationary : ∀ x ∈ Ioo 0 d, HasDerivAt (fun t => n t x) 0 t₀) :
    ∀ x ∈ Ioo 0 d, deriv (deriv (n t₀)) x = 0 := by
  intro x hx
  have hj : j = fun y => -D * deriv (n t₀) y := funext hFick
  have hZero : deriv j x = 0 := by
    have hEq := (hContinuity x hx).unique (hStationary x hx)
    linarith
  rw [hj, deriv_const_mul _ (hDiff2 x)] at hZero
  rcases mul_eq_zero.mp hZero with hNeg | hSecond
  · exact absurd (neg_eq_zero.mp hNeg) hD
  · exact hSecond

/-- **Coble creep from conservation, face equilibrium and the mass balance.** Along the
grain-boundary channel the vacancy field `n σ t x` at stress `σ` obeys the continuity equation,
Fick's first law `j = −D_gb,v ∂ₓ n` and is stationary at `t₀`; at the tensile face (`x = 0`,
normal stress `σ`) and the compressive face (`x = d`, normal stress `−σ`) the vacancy chemical
potential `kT ln(n/c₀) − sΩ` vanishes. The equiaxed grain (`ℓ = w = d` at `t₀`) plates on its
tensile faces the atoms carried through the channel cross-section `δ × L` by the flux `j σ x₀`,
and `D_gb = D_gb,v c₀ Ω`. Then the strain rate `ℓ'/ℓ` equals `(2 δ D_gb / d³) sinh(σΩ/kT)`, is at
least `2 σ Ω δ D_gb / (k T d³)` for `σ ≥ 0`, and has that slope as `σ → 0`. -/
theorem coble_strain_rate_of_face_equilibrium (n : ℝ → ℝ → ℝ → ℝ) (j : ℝ → ℝ → ℝ)
    (ℓ w : ℝ → ℝ → ℝ) (d δ L Dgbv c₀ Ω kT Dgb x₀ t₀ : ℝ)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hL : 0 < L) (hDgbv : 0 < Dgbv) (hc₀ : 0 < c₀) (hΩ : 0 < Ω)
    (hkT : 0 < kT) (hx₀ : x₀ ∈ Icc 0 d)
    (hDiff : ∀ σ, Differentiable ℝ (n σ t₀)) (hDiff2 : ∀ σ, Differentiable ℝ (deriv (n σ t₀)))
    (hFick : ∀ σ x, j σ x = -Dgbv * deriv (n σ t₀) x)
    (hContinuity : ∀ σ, ∀ x ∈ Ioo 0 d, HasDerivAt (fun t => n σ t x) (-deriv (j σ) x) t₀)
    (hStationary : ∀ σ, ∀ x ∈ Ioo 0 d, HasDerivAt (fun t => n σ t x) 0 t₀)
    (hPosTensile : ∀ σ, 0 < n σ t₀ 0) (hPosCompressive : ∀ σ, 0 < n σ t₀ d)
    (hEquilTensile : ∀ σ, kT * Real.log (n σ t₀ 0 / c₀) - σ * Ω = 0)
    (hEquilCompressive : ∀ σ, kT * Real.log (n σ t₀ d / c₀) - (-σ) * Ω = 0)
    (hLength : ∀ σ, ℓ σ t₀ = d) (hWidth : ∀ σ, w σ t₀ = d)
    (hDeposit : ∀ σ, deriv (ℓ σ) t₀ * (w σ t₀ * L) = (δ * L) * j σ x₀ * Ω)
    (hDiffusivity : Dgb = Dgbv * c₀ * Ω) :
    (∀ σ, deriv (ℓ σ) t₀ / ℓ σ t₀ = 2 * δ * Dgb / d ^ 3 * Real.sinh (σ * Ω / kT)) ∧
      (∀ σ, 0 ≤ σ → 2 * σ * Ω * δ * Dgb / (kT * d ^ 3) ≤ deriv (ℓ σ) t₀ / ℓ σ t₀) ∧
      Tendsto (fun σ => deriv (ℓ σ) t₀ / ℓ σ t₀ / σ) (𝓝[≠] 0)
        (𝓝 (2 * Ω * δ * Dgb / (kT * d ^ 3))) := by
  have hSteady : ∀ σ, ∀ x ∈ Ioo 0 d, deriv (deriv (n σ t₀)) x = 0 := fun σ =>
    steady_of_continuity_fick (n σ) (j σ) Dgbv d t₀ hDgbv.ne' (hDiff2 σ) (hFick σ)
      (hContinuity σ) (hStationary σ)
  have hTensile : ∀ σ, n σ t₀ 0 = c₀ * Real.exp (σ * Ω / kT) := fun σ =>
    vacancy_face_concentration _ c₀ σ Ω kT hkT hc₀ (hPosTensile σ) (hEquilTensile σ)
  have hCompressive : ∀ σ, n σ t₀ d = c₀ * Real.exp (-(σ * Ω / kT)) := by
    intro σ
    rw [vacancy_face_concentration _ c₀ (-σ) Ω kT hkT hc₀ (hPosCompressive σ)
      (hEquilCompressive σ), neg_mul, neg_div]
  have hDepositFick : ∀ σ, deriv (ℓ σ) t₀ * (w σ t₀ * L) =
      (δ * L) * (-Dgbv * deriv (n σ t₀) x₀) * Ω := by
    intro σ
    rw [hDeposit σ, hFick σ x₀]
  exact coble_strain_rate_single_channel (fun σ => n σ t₀) ℓ w d δ L Dgbv c₀ Ω kT Dgb x₀ t₀
    hd hδ hL hDgbv.le hc₀.le hΩ hkT hx₀ hDiff hDiff2 hSteady hTensile hCompressive hLength
    hWidth hDepositFick hDiffusivity

end Coelestis.Microstructure
