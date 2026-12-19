import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# AM-25 · Magnetic Feshbach resonance at the elastic s-wave threshold

An isolated closed-channel bound state has bare detuning `μ * (B - Bc)` relative to the
open-channel threshold. Here `μ` is the differential magnetic moment and `Bc` is the field
at the bare crossing. In this scalar threshold model the open channel contributes a real,
field-independent energy shift `shift` and a real, field-independent background length
`aBg`. The closed-state amplitude `z` is driven by the open channel with coupling `g`;
the same real coefficient gives its contribution to the scattering length `a` in the
chosen threshold normalization. The squared coefficient `g ^ 2` represents the nonnegative
threshold coupling strength (the product `a_bg * Γ₀` in Chin et al.).

The projected equations are `a = aBg + g * z` and
`(μ * (B - Bc) + shift) * z = -g`. Factoring the dressed detuning and eliminating `z`
gives the unique solution off the dressed crossing `B0 = Bc - shift / μ` and the signed
magnetic width `g ^ 2 / (aBg * μ)`. At the crossing a nonzero coupling makes the driven
equation inconsistent at finite amplitude. The scattering-length curve has a simple pole,
as witnessed by its nonzero punctured-limit residue.

This is an assumption-based threshold reduction. It does not derive the scalar coefficients
from a microscopic potential, or treat finite collision energies, multiple resonances or
inelastic channels. See Chin, Grimm, Julienne and Tiesinga, Rev. Mod. Phys. 82, 1225 (2010),
Eqs. (17)–(22), https://doi.org/10.1103/RevModPhys.82.1225.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Filter Topology

/-- The open-channel length readout and the driven dressed closed-state equation at zero energy. -/
def feshbachThresholdEquations (aBg μ Bc shift g B z a : ℝ) : Prop :=
  a = aBg + g * z ∧ (μ * (B - Bc) + shift) * z = -g

/-- Off the dressed crossing, elimination gives the closed-state amplitude and
the standard magnetic scattering-length formula. -/
theorem magneticFeshbach_scatteringLength_iff
    (aBg μ Bc shift g B z a : ℝ) (hBg : aBg ≠ 0) (hMoment : μ ≠ 0)
    (hField : B ≠ Bc - shift / μ) :
    feshbachThresholdEquations aBg μ Bc shift g B z a ↔
      z = -g / (μ * (B - (Bc - shift / μ))) ∧
      a = aBg * (1 - (g ^ 2 / (aBg * μ)) / (B - (Bc - shift / μ))) := by
  have hOffset : B - (Bc - shift / μ) ≠ 0 := sub_ne_zero.mpr hField
  have hDetuning : μ * (B - Bc) + shift = μ * (B - (Bc - shift / μ)) := by
    field_simp
    ring
  have hDressed := mul_ne_zero hMoment hOffset
  have hReadout : aBg + g * (-g / (μ * (B - (Bc - shift / μ)))) =
      aBg * (1 - (g ^ 2 / (aBg * μ)) / (B - (Bc - shift / μ))) := by
    field_simp
    ring
  unfold feshbachThresholdEquations
  rw [hDetuning]
  constructor
  · rintro ⟨hLength, hClosed⟩
    have hAmplitude := (eq_div_iff hDressed).mpr (by simpa [mul_comm] using hClosed)
    exact ⟨hAmplitude, by rw [hLength, hAmplitude, hReadout]⟩
  · rintro ⟨hAmplitude, hLength⟩
    refine ⟨by rw [hAmplitude, hReadout, hLength], ?_⟩
    simpa [mul_comm] using (eq_div_iff hDressed).mp hAmplitude

/-- At the dressed crossing, a nonzero drive admits no finite solution. -/
theorem magneticFeshbach_noSolution_atResonance
    (aBg μ Bc shift g z a : ℝ) (hMoment : μ ≠ 0) (hCoupling : g ≠ 0) :
    ¬ feshbachThresholdEquations aBg μ Bc shift g (Bc - shift / μ) z a := by
  have hDetuning : μ * ((Bc - shift / μ) - Bc) + shift = 0 := by
    field_simp
    ring
  intro hEquations
  have hClosed := hEquations.2
  rw [hDetuning, zero_mul] at hClosed
  exact hCoupling (by linarith)

/-- The standard off-resonance scattering length has a nonzero simple-pole residue. -/
theorem magneticFeshbach_residue
    (aBg μ Bc shift g : ℝ) (hBg : aBg ≠ 0) (hMoment : μ ≠ 0) (hCoupling : g ≠ 0) :
    let B0 := Bc - shift / μ
    let width := g ^ 2 / (aBg * μ)
    Tendsto (fun B : ℝ => (B - B0) * (aBg * (1 - width / (B - B0))))
      (𝓝[≠] B0) (𝓝 (-(g ^ 2 / μ))) ∧ -(g ^ 2 / μ) ≠ 0 := by
  dsimp only
  refine ⟨?_, neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ hCoupling) hMoment)⟩
  let B0 := Bc - shift / μ
  have hContinuous : Continuous (fun B : ℝ => (B - B0) * aBg - g ^ 2 / μ) := by
    fun_prop
  have hLimit : Tendsto (fun B : ℝ => (B - B0) * aBg - g ^ 2 / μ)
      (𝓝[≠] B0) (𝓝 (-(g ^ 2 / μ))) := by
    have hAt : ContinuousAt (fun B : ℝ => (B - B0) * aBg - g ^ 2 / μ) B0 :=
      hContinuous.continuousAt
    simpa using hAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {B0}ᶜ))
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hOffset : B - B0 ≠ 0 := sub_ne_zero.mpr hB
  change (B - B0) * aBg - g ^ 2 / μ =
    (B - B0) * (aBg * (1 - (g ^ 2 / (aBg * μ)) / (B - B0)))
  field_simp

end Coelestis.AMOPhysics
