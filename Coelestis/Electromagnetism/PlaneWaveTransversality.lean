import Coelestis.Electromagnetism.PlaneWaveLongitudinalComponent
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Order.Basic

/-!
# When the longitudinal constant of a plane wave vanishes, and the dispersion relation (EL-06)

Theory. Vacuum Maxwell equations for fields that depend only on the phase `k · x - ω t`.

Setting. `plane_wave_longitudinal_constant` (EL-48) shows that Gauss's law fixes `k · E` across
phases. It does not make the constant zero.

Main results.
* `plane_wave_transverse_of_zero_datum`, `plane_wave_transverse_of_decay`: the longitudinal part
  vanishes if it vanishes at one phase, or if it tends to zero along the phase.
* `plane_wave_uniform_longitudinal_field`: a uniform field along `k ≠ 0` satisfies Gauss's law and
  is longitudinal, so a zero datum is a genuine extra hypothesis.
* `plane_wave_dispersion`: if at some phase the electric rate `e` is nonzero, the two curl
  equations and Gauss's law force `ω² = c² |k|²`; the propagation speed is an output.

Proof sketch. A constant equals its value at the given phase or its limit. `k × (k × e)` is
`-|k|² e` for transverse `e`, and equals `-(ω/c)² e` by the curl equations.

Not covered: waves in media, superpositions, regularity below differentiability.

Catalogue id: EL-06. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset Filter Topology Matrix

/-- One zero longitudinal datum makes the wave transverse at every phase. -/
theorem plane_wave_transverse_of_zero_datum {n : ℕ} (k : Fin n → ℝ)
    (E : Fin n → ℝ → ℝ) (hE : ∀ i, Differentiable ℝ (E i))
    (hGauss : ∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0)
    (z₀ : ℝ) (hDatum : (∑ i, k i * E i z₀) = 0) (z : ℝ) : (∑ i, k i * E i z) = 0 := by
  exact (plane_wave_longitudinal_constant k E hE hGauss z z₀).trans hDatum

/-- Decay of the longitudinal component along the phase makes the wave transverse. -/
theorem plane_wave_transverse_of_decay {n : ℕ} (k : Fin n → ℝ)
    (E : Fin n → ℝ → ℝ) (hE : ∀ i, Differentiable ℝ (E i))
    (hGauss : ∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0)
    (hDecay : Tendsto (fun z => ∑ i, k i * E i z) atTop (𝓝 0)) (z : ℝ) :
    (∑ i, k i * E i z) = 0 := by
  have hConstant (t : ℝ) : (∑ i, k i * E i t) = ∑ i, k i * E i z :=
    plane_wave_longitudinal_constant k E hE hGauss t z
  have hValue : Tendsto (fun t => ∑ i, k i * E i t) atTop (𝓝 (∑ i, k i * E i z)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hConstant t).symm)
  exact tendsto_nhds_unique hValue hDecay

/-- **The zero datum cannot be dropped.** The uniform field `E = k` satisfies Gauss's law at every
phase and has nonzero longitudinal component. -/
theorem plane_wave_uniform_longitudinal_field {n : ℕ} (k : Fin n → ℝ) (hk : k ≠ 0) :
    let E : Fin n → ℝ → ℝ := fun i _ => k i
    (∀ i, Differentiable ℝ (E i)) ∧
      (∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0) ∧
      ∀ z, (∑ i, k i * E i z) ≠ 0 := by
  dsimp only
  refine ⟨fun _ => differentiable_const _, ?_, ?_⟩
  · intro _
    simp
  · intro _
    exact fun h => hk (dotProduct_self_eq_zero.mp h)

/-- **Dispersion relation.** `e` and `b` are the phase derivatives of the electric and magnetic
profiles at one phase; `hFaraday`, `hAmpere`, `hGauss` are Maxwell's vacuum equations there. -/
theorem plane_wave_dispersion (k e b : Fin 3 → ℝ) (ω c : ℝ) (hc : c ≠ 0) (he : e ≠ 0)
    (hGauss : k ⬝ᵥ e = 0) (hFaraday : crossProduct k e = ω • b)
    (hAmpere : crossProduct k b = (-(ω / c ^ 2)) • e) : ω ^ 2 = c ^ 2 * (k ⬝ᵥ k) := by
  have hCross := congrArg (crossProduct k) hFaraday
  rw [cross_cross_eq_smul_sub_smul', hGauss, zero_smul, zero_sub, map_smul,
    hAmpere, smul_smul] at hCross
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hComponent := congrFun hCross i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hComponent
  have hi' : e i ≠ 0 := hi
  have hScalar : -(k ⬝ᵥ k) = ω * -(ω / c ^ 2) :=
    mul_right_cancel₀ hi' (by simpa only [neg_mul] using hComponent)
  field_simp [hc] at hScalar
  nlinarith only [hScalar]

end Coelestis.Electromagnetism
