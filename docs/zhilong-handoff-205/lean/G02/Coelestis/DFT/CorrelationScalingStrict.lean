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
Catalogue id: DF-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open DFT.Continuum.General.Scaling QM.ManyBody.CoordinateScaling

variable {d : ℕ}

private theorem correlation_scaled_eq (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (s : Trial n w ρ) (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹) :
    correlation n w (scaleDensity γ ρ) =
      γ ^ 2 * (s.val.kinetic - kineticEnergy n w ρ) +
        γ * (s.val.interaction w - hartreeExchange n w ρ) := by
  have hInv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
  have hCost : functional n w ρ γ⁻¹ = s.val.kinetic + γ⁻¹ * s.val.interaction w := hAttain.symm
  unfold correlation
  rw [functional_scale n w ρ hγ 1, kinetic_scale n w ρ hγ, hartreeExchange_scale n w ρ hγ,
    one_div, hCost]
  linear_combination (γ * s.val.interaction w) * hInv

/-- Lower bound on the Levy–Perdew gap by the kinetic part of the correlation energy. -/
theorem correlation_scale_gap (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 1 < γ) (hBounded : BoundedSearch n w ρ 1) (s : Trial n w ρ)
    (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹) :
    γ * (γ - 1) * (s.val.kinetic - kineticEnergy n w ρ) ≤
      correlation n w (scaleDensity γ ρ) - γ * correlation n w ρ := by
  have hPos : 0 < γ := by linarith
  have hUnit : functional n w ρ 1 ≤ s.val.kinetic + 1 * s.val.interaction w :=
    ciInf_le hBounded s
  rw [correlation_scaled_eq n w ρ hPos s hAttain]
  unfold correlation
  nlinarith [mul_le_mul_of_nonneg_left hUnit hPos.le]

/-- Compression strictly raises the correlation energy above linear scaling whenever the
correlation energy is negative and the scaled search has a minimizer. -/
theorem correlation_scale_strict (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 1 < γ) (hBounded : BoundedSearch n w ρ 1) (hKinetic : BoundedSearch n w ρ 0)
    (s : Trial n w ρ) (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹)
    (hCorr : correlation n w ρ < 0) :
    γ * correlation n w ρ < correlation n w (scaleDensity γ ρ) := by
  have hPos : 0 < γ := by linarith
  have hLe : kineticEnergy n w ρ ≤ s.val.kinetic := by
    have h : functional n w ρ 0 ≤ cost n w ρ 0 s := ciInf_le hKinetic s
    simpa [kineticEnergy, cost] using h
  rcases hLe.lt_or_eq with hLt | hEq
  · have hGap := correlation_scale_gap n w ρ hγ hBounded s hAttain
    have hStrict : 0 < γ * (γ - 1) * (s.val.kinetic - kineticEnergy n w ρ) :=
      mul_pos (mul_pos hPos (by linarith)) (by linarith)
    linarith
  · have hBelow : BddBelow (Set.range fun t : KineticMin n w ρ => t.val.val.interaction w) := by
      obtain ⟨L, hL⟩ := hBounded
      refine ⟨L - kineticEnergy n w ρ, ?_⟩
      rintro _ ⟨t, rfl⟩
      have h : L ≤ t.val.val.kinetic + 1 * t.val.val.interaction w := hL ⟨t.val, rfl⟩
      have hKin : t.val.val.kinetic = kineticEnergy n w ρ := t.property
      simp only
      linarith
    have hExchange : hartreeExchange n w ρ ≤ s.val.interaction w :=
      ciInf_le hBelow (⟨s, hEq.symm⟩ : KineticMin n w ρ)
    rw [correlation_scaled_eq n w ρ hPos s hAttain, ← hEq, sub_self, mul_zero, zero_add]
    have hRight : 0 ≤ γ * (s.val.interaction w - hartreeExchange n w ρ) :=
      mul_nonneg hPos.le (by linarith)
    have hLeft : γ * correlation n w ρ < 0 := mul_neg_of_pos_of_neg hPos hCorr
    linarith

end Coelestis.DFT
