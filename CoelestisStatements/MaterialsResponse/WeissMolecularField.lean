import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# MR-04 · Weiss molecular field (statement)

**Theory.** Weiss (1907): each magnetic moment in a solid feels, besides the applied field `B`,
an internal "molecular field" `γ M` proportional to the magnetization `M` itself. For `n` moments
per unit volume, each a spin ½ with moment `μ` that points either along or against the field, the
Boltzmann average gives the self-consistency equation

`M = n μ tanh(μ (B + γ M) / (k_B T))`.

With the Curie constant `C = n μ² / k_B` and the Curie temperature `T_c = γ C`:
* **Curie law** (no molecular field, `γ = 0`): `M = n μ tanh(μ B / (k_B T))` and the zero-field
  susceptibility is `χ = dM/dB |_{B=0} = C / T`;
* **self-consistent magnetization**: for `T ≥ T_c` the equation has exactly one solution `M(B)`
  for every field `B`, so the magnetization curve is a well-defined function;
* **Curie temperature**: in zero field a non-zero (spontaneous) magnetization exists iff
  `T < T_c`;
* **Curie–Weiss law**: for `T > T_c` the zero-field magnetization is `0` and the susceptibility is
  `χ = dM/dB |_{B=0} = C / (T − T_c)`.

**Setting.** Real numbers in one consistent unit system (SI: `μ₀` absorbed into `γ`, or Gaussian).
Spin ½ (two orientations, the Brillouin function `B_{1/2} = tanh`). `n > 0`, `μ > 0`, `k_B > 0`,
`T > 0` and the comparison of `T` with `T_c` are explicit hypotheses. The molecular-field
constant `γ` may have either sign (for `γ ≤ 0`, `T_c ≤ 0` and there is never spontaneous order).
"Magnetization curve" means any function `M : ℝ → ℝ` that solves the self-consistency equation
at every field; `weiss_existsUnique_curve` shows there is exactly one for `T ≥ T_c`. `tanh` and
`HasDerivAt` are Mathlib's. The zero-field critical-point and uniqueness results are those of
CP-01 (Curie–Weiss mean-field model) in dimensioned variables.

**Not covered.** Where the molecular field comes from (Heisenberg exchange, MR-07) and the
mean-field derivation from a lattice model; spins `J > ½` (general Brillouin function); which
solution is thermodynamically stable below `T_c` (three solutions for small `B`); the critical
behaviour `M ∼ (T_c − T)^{1/2}` and the specific-heat jump; antiferromagnetic sublattices and the
Néel temperature (the negative-`γ` case here is only a uniform paramagnet with a negative
Curie–Weiss temperature); demagnetizing fields and domains.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/WeissMolecularField.lean` under the same names.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real

/-- Curie constant `C = n μ² / k_B` of `n` spin-½ moments `μ` per unit volume. -/
noncomputable def curieConstant (n μ kB : ℝ) : ℝ := n * μ ^ 2 / kB

/-- Weiss Curie temperature `T_c = γ C` for the molecular-field constant `γ`. -/
noncomputable def weissCurieTemperature (n μ kB γ : ℝ) : ℝ := γ * curieConstant n μ kB

/-- Weiss self-consistency equation for the magnetization `M` at applied field `B` and
temperature `T`: `M = n μ tanh(μ (B + γ M) / (k_B T))`. -/
def WeissSelfConsistent (n μ kB γ T B M : ℝ) : Prop :=
  M = n * μ * tanh (μ * (B + γ * M) / (kB * T))

/-- **Curie law.** Without molecular field (`γ = 0`) the magnetization
`M(B) = n μ tanh(μ B / (k_B T))` solves the self-consistency equation at every field, and its
zero-field susceptibility is `dM/dB = C / T`. -/
theorem curie_law {n μ kB T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB) (hT : 0 < T) :
    (∀ B, WeissSelfConsistent n μ kB 0 T B (n * μ * tanh (μ * B / (kB * T)))) ∧
      HasDerivAt (fun B => n * μ * tanh (μ * B / (kB * T))) (curieConstant n μ kB / T) 0 := by
  sorry

/-- **Self-consistent magnetization.** For `T ≥ T_c` there is exactly one magnetization curve:
a unique function `M` with `M(B) = n μ tanh(μ (B + γ M(B)) / (k_B T))` for every field `B`. -/
theorem weiss_existsUnique_curve {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) (hTc : weissCurieTemperature n μ kB γ ≤ T) :
    ∃! M : ℝ → ℝ, ∀ B, WeissSelfConsistent n μ kB γ T B (M B) := by
  sorry

/-- **Curie temperature.** In zero field a non-zero (spontaneous) magnetization solving the
self-consistency equation exists iff `T < T_c = γ C`. -/
theorem weiss_spontaneous_iff {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) :
    (∃ M, M ≠ 0 ∧ WeissSelfConsistent n μ kB γ T 0 M) ↔ T < weissCurieTemperature n μ kB γ := by
  sorry

/-- **Curie–Weiss law.** Above the Curie temperature (`T > T_c`, `T > 0`), every magnetization
curve vanishes in zero field and has the zero-field susceptibility
`χ = dM/dB |_{B=0} = C / (T − T_c)`. -/
theorem curieWeiss_susceptibility {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) (hTc : weissCurieTemperature n μ kB γ < T) {M : ℝ → ℝ}
    (hM : ∀ B, WeissSelfConsistent n μ kB γ T B (M B)) :
    M 0 = 0 ∧
      HasDerivAt M (curieConstant n μ kB / (T - weissCurieTemperature n μ kB γ)) 0 := by
  sorry

end Coelestis.MaterialsResponse
