import CoelestisStatements.QuantumDynamics.WignerFreeTransport
import CoelestisStatements.QuantumDynamics.WignerGaussian

/-! Opposite times separate the exact free phases of a spatially displaced Gaussian. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory SchwartzMap ComplexConjugate

namespace Coelestis.QuantumDynamics

/-- A Gaussian centered at x=1 propagates with the physical p=1 characteristic.
At x=2 the two times +1 and −1 probe the centered profile at x=0 and x=2. -/
example : ∃ ψ : 𝓢(ℝ, ℂ),
    (∀ x : ℝ, ψ x = (Real.exp (-((x - 1) ^ 2) / 2) : ℂ)) ∧
    wigner 1 (freeFlow 1 1 1 ψ) 2 1 =
      ((Real.exp (-1) / Real.sqrt Real.pi : ℝ) : ℂ) ∧
    wigner 1 (freeFlow 1 1 (-1) ψ) 2 1 =
      ((Real.exp (-5) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_gaussian
  let ψ := wignerAffS (-1) 1 (by norm_num) φ
  have hψ (x : ℝ) : ψ x = φ (x - 1) := by
    change φ (-1 + 1 * x) = φ (x - 1)
    congr 1
    ring
  have hShift (x p : ℝ) : wigner 1 ψ x p = wigner 1 φ (x - 1) p := by
    unfold wigner
    refine congrArg (fun v : ℂ => ((2 * Real.pi * 1 : ℝ) : ℂ)⁻¹ * v) ?_
    apply integral_congr_ae
    filter_upwards with y
    rw [wignerCorr, wignerCorr, hψ, hψ,
      show x + y / 2 - 1 = (x - 1) + y / 2 by ring,
      show x - y / 2 - 1 = (x - 1) - y / 2 by ring]
  refine ⟨ψ, fun x => (hψ x).trans (hφ (x - 1)), ?_, ?_⟩
  · rw [wigner_free_flow_transport 1 1 zero_lt_one zero_lt_one, hShift, wigner_gaussian φ hφ]
    norm_num
  · rw [wigner_free_flow_transport 1 1 zero_lt_one zero_lt_one, hShift, wigner_gaussian φ hφ]
    norm_num

end Coelestis.QuantumDynamics
