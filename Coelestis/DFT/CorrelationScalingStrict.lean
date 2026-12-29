import DFT.Continuum.General.CoordinateScaling

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.LinearCombination

/-!
# DF-08 · Quantitative and strict Levy–Perdew inequality for compression

Setting of DF-08: spinless fermions, a symmetric pair kernel homogeneous of degree `-1`, and
the Levy search over finite-interaction H¹ states. For `γ > 1` let `s` be a minimizer of the
coupled search at coupling `1/γ` and density `ρ`. Then
`E_c[ρ_γ] - γ E_c[ρ] ≥ γ (γ - 1) (T[s] - T_s[ρ]) ≥ 0`, where `γ² (T[s] - T_s[ρ])` is the kinetic
correlation energy at the scaled density. Consequently the inequality `γ E_c[ρ] ≤ E_c[ρ_γ]` is
strict whenever `E_c[ρ] < 0`.

Explicit hypotheses: boundedness of the searches at couplings zero and one, and attainment at
coupling `1/γ`. Attainment is needed: for the abstract value set
`{(0,0)} ∪ {(1/n,-1) : n ≥ 1}` of (kinetic, interaction) pairs the correlation energy is
`-λ` at every coupling `λ` and equality holds with nonzero correlation.
Proof sketch: insert `s` in the unit-coupling search. If `T[s] = T_s` then `s` is a kinetic
minimizer, so its interaction is at least the Hartree–exchange energy and `E_c[ρ_γ] ≥ 0`.
Catalogue id: DF-08. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open DFT.Continuum.General.Scaling QM.ManyBody.CoordinateScaling

variable {d : ℕ}

/-- Lower bound on the Levy–Perdew gap by the kinetic part of the correlation energy. -/
theorem correlation_scale_gap (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 1 < γ) (hBounded : BoundedSearch n w ρ 1) (s : Trial n w ρ)
    (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹) :
    γ * (γ - 1) * (s.val.kinetic - kineticEnergy n w ρ) ≤
      correlation n w (scaleDensity γ ρ) - γ * correlation n w ρ := by
  have hp : 0 < γ := zero_lt_one.trans hγ
  have hUnit : functional n w ρ 1 ≤ cost n w ρ 1 s := ciInf_le hBounded s
  have hMultiply := mul_le_mul_of_nonneg_left hUnit hp.le
  have hValue : γ ^ 2 * functional n w ρ γ⁻¹ =
      γ * cost n w ρ 1 s + γ * (γ - 1) * s.val.kinetic := by
    rw [← hAttain]
    unfold cost
    field_simp [hp.ne']
    ring
  unfold correlation
  rw [functional_scale n w ρ hp, kinetic_scale n w ρ hp, hartreeExchange_scale n w ρ hp,
    one_div, hValue]
  linarith only [hMultiply]

/-- Compression strictly raises the correlation energy above linear scaling whenever the
correlation energy is negative and the scaled search has a minimizer. -/
theorem correlation_scale_strict (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 1 < γ) (hBounded : BoundedSearch n w ρ 1) (hKinetic : BoundedSearch n w ρ 0)
    (s : Trial n w ρ) (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹)
    (hCorr : correlation n w ρ < 0) :
    γ * correlation n w ρ < correlation n w (scaleDensity γ ρ) := by
  have hp : 0 < γ := zero_lt_one.trans hγ
  have hK : kineticEnergy n w ρ ≤ s.val.kinetic := calc
    _ ≤ cost n w ρ 0 s := ciInf_le hKinetic s
    _ = _ := by simp [cost]
  rcases hK.eq_or_lt with hEq | hGap
  · have hBelow : BddBelow (Set.range fun t : KineticMin n w ρ => t.val.val.interaction w) := by
      refine ⟨functional n w ρ 1 - kineticEnergy n w ρ, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hCost : functional n w ρ 1 ≤ cost n w ρ 1 t.val := ciInf_le hBounded t.val
      simpa [cost, t.property, sub_le_iff_le_add, add_comm] using hCost
    have hHE : hartreeExchange n w ρ ≤ s.val.interaction w := by
      exact ciInf_le hBelow (⟨s, hEq.symm⟩ : KineticMin n w ρ)
    have hValue : γ ^ 2 * functional n w ρ γ⁻¹ =
        γ ^ 2 * kineticEnergy n w ρ + γ * s.val.interaction w := by
      rw [← hAttain]
      unfold cost
      rw [← hEq]
      field_simp [hp.ne']
    have hScaled : 0 ≤ correlation n w (scaleDensity γ ρ) := by
      unfold correlation
      rw [functional_scale n w ρ hp, kinetic_scale n w ρ hp, hartreeExchange_scale n w ρ hp,
        one_div, hValue]
      linarith only [mul_le_mul_of_nonneg_left hHE hp.le]
    exact (mul_neg_of_pos_of_neg hp hCorr).trans_le hScaled
  · have hPositive : 0 < γ * (γ - 1) * (s.val.kinetic - kineticEnergy n w ρ) :=
      mul_pos (mul_pos hp (sub_pos.mpr hγ)) (sub_pos.mpr hGap)
    have hScale := correlation_scale_gap n w ρ hγ hBounded s hAttain
    linarith only [hScale, hPositive]

end Coelestis.DFT
