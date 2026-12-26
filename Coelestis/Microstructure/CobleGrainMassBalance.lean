import Coelestis.Microstructure.DiffusionalCreepBVP

/-!
# MK-18 · Coble creep: the flux-to-strain conversion from the mass balance of a grain

**Theory.** In Coble creep, vacancies (equivalently atoms, in the opposite direction) diffuse
along grain boundaries from faces under compression to faces under tension. MK-18.2
(`coble_strain_rate`) solves the steady one-dimensional vacancy boundary-value problem along a
boundary path of width `δ` and length `d` and then converts the boundary flux `J_gb` into a
strain rate by the explicit model input `ε̇ = (δ / d) J_gb Ω / d`. This module derives that
conversion from the conservation of matter for a prismatic grain, so that the Coble law follows
from the boundary-value problem and the mass balance, without the conversion hypothesis.

**Setting.** A rectangular prismatic grain of length `ℓ(t)` along the tensile axis, width `w(t)`
along the compressive axis and constant depth `L > 0` (plane geometry). At the instant `t₀` the
grain is equiaxed, `ℓ(t₀) = w(t₀) = d > 0`. Matter reaches the two tensile faces through `m ≥ 0`
grain-boundary channels, each of cross-section `δ × L`, carrying the number flux density `J`
(atoms per unit area per unit time); each atom occupies the volume `Ω`.

**Assumptions (explicit hypotheses).**
* `hDeposit`: the tensile faces (total area `w L` normal to the tensile axis) advance by plating
  the arriving atoms uniformly: `ℓ' · (w L) = m (δ L) J Ω`.
* `hRemove`: the compressive faces recede by the same volume: `w' · (ℓ L) = −m (δ L) J Ω`.
* For the Coble law, the flux `J` is the Fick flux `−D_gb,v c'` of the steady boundary profile of
  MK-18.2 (same Boltzmann boundary values, same diffusivity identification).

**What is derived.**
* `grain_mass_balance_strain_rate`: the true strain rate `ℓ'/ℓ` equals `(m δ / d) J Ω / d`, the
  lateral strain rate is its negative (no volume change) and the grain volume `ℓ w L` is
  stationary.
* `coble_strain_rate_of_mass_balance`: with `J` the steady boundary flux,
  `ℓ'/ℓ = (2 m δ D_gb / d³) sinh(σΩ/kT)`, at least `2 σ Ω m δ D_gb / (k T d³)` for `σ ≥ 0`, with that
  slope as `σ → 0`.
* `coble_strain_rate_single_channel`: for one channel (`m = 1`) the elongation rate obeys exactly
  the three conclusions of MK-18.2; the conversion `ε̇ = (δ/d) J Ω / d` is no longer a hypothesis.

**Version.** Plane prismatic grain, uniform plating on the tensile faces, small strain at an
equiaxed instant, one-dimensional boundary path of length `d` as in MK-18.2. The channel count
`m` (how many boundary channels of the network feed one grain) is a geometric input, not derived.

**Proof sketch.** Divide the plating balance by the face area `d L`, divide by `ℓ = d`, and
substitute into MK-18.2 with the effective width `m δ`.

**Not covered.** The channel count and Coble's numerical prefactor for a three-dimensional grain
network, non-uniform plating and the resulting internal stresses, grain-boundary sliding, and
interface-reaction control.

Catalogue id: MK-18 (proposed MK-18.3–MK-18.5). Statement and proof written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Microstructure

/-- **Mass balance of a prismatic grain.** A grain of length `ℓ`, width `w` and depth `L` is
equiaxed at `t₀` (`ℓ = w = d`). If the tensile faces plate the atoms arriving through `m`
boundary channels of cross-section `δ × L` with number flux density `J`
(`ℓ' · (w L) = m (δ L) J Ω`) and the compressive faces lose the same volume
(`w' · (ℓ L) = −m (δ L) J Ω`), then the strain rate is `ℓ'/ℓ = (m δ / d) J Ω / d`, the lateral
strain rate is `−ℓ'/ℓ`, and the grain volume `ℓ w L` is stationary. -/
theorem grain_mass_balance_strain_rate (ℓ w : ℝ → ℝ) (ℓ' w' t₀ d L m δ J Ω : ℝ)
    (hd : 0 < d) (hL : 0 < L) (hLength : ℓ t₀ = d) (hWidth : w t₀ = d)
    (hℓ : HasDerivAt ℓ ℓ' t₀) (hw : HasDerivAt w w' t₀)
    (hDeposit : ℓ' * (w t₀ * L) = m * (δ * L) * J * Ω)
    (hRemove : w' * (ℓ t₀ * L) = -(m * (δ * L) * J * Ω)) :
    ℓ' / ℓ t₀ = m * δ / d * J * Ω / d ∧ w' / w t₀ = -(ℓ' / ℓ t₀) ∧
      HasDerivAt (fun t => ℓ t * w t * L) 0 t₀ := by
  have hℓ' : ℓ' = m * δ * J * Ω / d := by
    rw [hWidth] at hDeposit
    rw [eq_div_iff hd.ne']
    apply mul_right_cancel₀ hL.ne'
    linear_combination hDeposit
  have hw' : w' = -(m * δ * J * Ω) / d := by
    rw [hLength] at hRemove
    rw [eq_div_iff hd.ne']
    apply mul_right_cancel₀ hL.ne'
    linear_combination hRemove
  refine ⟨?_, ?_, ?_⟩
  · rw [hLength, hℓ']
    ring
  · rw [hLength, hWidth, hℓ', hw']
    ring
  · refine ((hℓ.mul hw).mul_const L).congr_deriv ?_
    rw [hLength, hWidth, hℓ', hw']
    ring

/-- **Coble creep from the boundary-value problem and the mass balance.** Along the
grain-boundary path the vacancy profile solves the steady problem of MK-18.2 at every stress
`σ`; the elongation rate `ℓ'` of the equiaxed grain (`ℓ = w = d` at `t₀`) plates the atoms
carried by `m` boundary channels of cross-section `δ × L` with the Fick flux `−D_gb,v c'(x₀)`,
and `D_gb = D_gb,v c₀ Ω`. Then the strain rate `ℓ'/ℓ` equals `(2 m δ D_gb / d³) sinh(σΩ/kT)`, is
at least `2 σ Ω m δ D_gb / (k T d³)` for `σ ≥ 0`, and has that slope as `σ → 0`. The elongation
rate is `deriv (ℓ σ) t₀`. -/
theorem coble_strain_rate_of_mass_balance (c : ℝ → ℝ → ℝ) (ℓ w : ℝ → ℝ → ℝ)
    (d δ m L Dgbv c₀ Ω kT Dgb x₀ t₀ : ℝ)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hL : 0 < L) (hDgbv : 0 ≤ Dgbv) (hc₀ : 0 ≤ c₀)
    (hΩ : 0 < Ω) (hkT : 0 < kT) (hx₀ : x₀ ∈ Icc 0 d)
    (hDiff : ∀ σ, Differentiable ℝ (c σ)) (hDiff2 : ∀ σ, Differentiable ℝ (deriv (c σ)))
    (hSteady : ∀ σ, ∀ x ∈ Ioo 0 d, deriv (deriv (c σ)) x = 0)
    (hTensile : ∀ σ, c σ 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : ∀ σ, c σ d = c₀ * Real.exp (-(σ * Ω / kT)))
    (hLength : ∀ σ, ℓ σ t₀ = d) (hWidth : ∀ σ, w σ t₀ = d)
    (hDeposit : ∀ σ,
      deriv (ℓ σ) t₀ * (w σ t₀ * L) = m * (δ * L) * (-Dgbv * deriv (c σ) x₀) * Ω)
    (hDiffusivity : Dgb = Dgbv * c₀ * Ω) :
    (∀ σ, deriv (ℓ σ) t₀ / ℓ σ t₀ = 2 * (m * δ) * Dgb / d ^ 3 * Real.sinh (σ * Ω / kT)) ∧
      (∀ σ, 0 ≤ σ →
        2 * σ * Ω * (m * δ) * Dgb / (kT * d ^ 3) ≤ deriv (ℓ σ) t₀ / ℓ σ t₀) ∧
      Tendsto (fun σ => deriv (ℓ σ) t₀ / ℓ σ t₀ / σ) (𝓝[≠] 0)
        (𝓝 (2 * Ω * (m * δ) * Dgb / (kT * d ^ 3))) := by
  have hStrain : ∀ σ, deriv (ℓ σ) t₀ / ℓ σ t₀ =
      m * δ / d * (-Dgbv * deriv (c σ) x₀) * Ω / d := by
    intro σ
    have hD := hDeposit σ
    rw [hWidth σ] at hD
    have hRate : deriv (ℓ σ) t₀ = m * δ * (-Dgbv * deriv (c σ) x₀) * Ω / d := by
      rw [eq_div_iff hd.ne']
      apply mul_right_cancel₀ hL.ne'
      linear_combination hD
    rw [hLength σ, hRate]
    ring
  exact coble_strain_rate c (fun σ => deriv (ℓ σ) t₀ / ℓ σ t₀) d (m * δ) Dgbv c₀ Ω kT Dgb x₀
    hd (mul_nonneg hm hδ) hDgbv hc₀ hΩ hkT hx₀ hDiff hDiff2 hSteady hTensile hCompressive
    hStrain hDiffusivity

/-- **One boundary channel.** With a single channel (`m = 1`) the elongation rate of the
equiaxed grain obeys the three conclusions of MK-18.2 (`coble_strain_rate`), now with the
conversion `ε̇ = (δ/d) J_gb Ω / d` derived from the plating balance instead of assumed. -/
theorem coble_strain_rate_single_channel (c : ℝ → ℝ → ℝ) (ℓ w : ℝ → ℝ → ℝ)
    (d δ L Dgbv c₀ Ω kT Dgb x₀ t₀ : ℝ)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hL : 0 < L) (hDgbv : 0 ≤ Dgbv) (hc₀ : 0 ≤ c₀) (hΩ : 0 < Ω)
    (hkT : 0 < kT) (hx₀ : x₀ ∈ Icc 0 d)
    (hDiff : ∀ σ, Differentiable ℝ (c σ)) (hDiff2 : ∀ σ, Differentiable ℝ (deriv (c σ)))
    (hSteady : ∀ σ, ∀ x ∈ Ioo 0 d, deriv (deriv (c σ)) x = 0)
    (hTensile : ∀ σ, c σ 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : ∀ σ, c σ d = c₀ * Real.exp (-(σ * Ω / kT)))
    (hLength : ∀ σ, ℓ σ t₀ = d) (hWidth : ∀ σ, w σ t₀ = d)
    (hDeposit : ∀ σ,
      deriv (ℓ σ) t₀ * (w σ t₀ * L) = (δ * L) * (-Dgbv * deriv (c σ) x₀) * Ω)
    (hDiffusivity : Dgb = Dgbv * c₀ * Ω) :
    (∀ σ, deriv (ℓ σ) t₀ / ℓ σ t₀ = 2 * δ * Dgb / d ^ 3 * Real.sinh (σ * Ω / kT)) ∧
      (∀ σ, 0 ≤ σ → 2 * σ * Ω * δ * Dgb / (kT * d ^ 3) ≤ deriv (ℓ σ) t₀ / ℓ σ t₀) ∧
      Tendsto (fun σ => deriv (ℓ σ) t₀ / ℓ σ t₀ / σ) (𝓝[≠] 0)
        (𝓝 (2 * Ω * δ * Dgb / (kT * d ^ 3))) := by
  have hStrain : ∀ σ, deriv (ℓ σ) t₀ / ℓ σ t₀ =
      δ / d * (-Dgbv * deriv (c σ) x₀) * Ω / d := by
    intro σ
    have hD := hDeposit σ
    rw [hWidth σ] at hD
    have hRate : deriv (ℓ σ) t₀ = δ * (-Dgbv * deriv (c σ) x₀) * Ω / d := by
      rw [eq_div_iff hd.ne']
      apply mul_right_cancel₀ hL.ne'
      linear_combination hD
    rw [hLength σ, hRate]
    ring
  exact coble_strain_rate c (fun σ => deriv (ℓ σ) t₀ / ℓ σ t₀) d δ Dgbv c₀ Ω kT Dgb x₀
    hd hδ hDgbv hc₀ hΩ hkT hx₀ hDiff hDiff2 hSteady hTensile hCompressive hStrain hDiffusivity

end Coelestis.Microstructure
