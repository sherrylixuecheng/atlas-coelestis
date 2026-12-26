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

/-- Lower bound on the Levy–Perdew gap by the kinetic part of the correlation energy. -/
theorem correlation_scale_gap (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 1 < γ) (hBounded : BoundedSearch n w ρ 1) (s : Trial n w ρ)
    (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹) :
    γ * (γ - 1) * (s.val.kinetic - kineticEnergy n w ρ) ≤
      correlation n w (scaleDensity γ ρ) - γ * correlation n w ρ := by
  sorry

/-- Compression strictly raises the correlation energy above linear scaling whenever the
correlation energy is negative and the scaled search has a minimizer. -/
theorem correlation_scale_strict (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) {γ : ℝ}
    (hγ : 1 < γ) (hBounded : BoundedSearch n w ρ 1) (hKinetic : BoundedSearch n w ρ 0)
    (s : Trial n w ρ) (hAttain : cost n w ρ γ⁻¹ s = functional n w ρ γ⁻¹)
    (hCorr : correlation n w ρ < 0) :
    γ * correlation n w ρ < correlation n w (scaleDensity γ ρ) := by
  sorry

end Coelestis.DFT
