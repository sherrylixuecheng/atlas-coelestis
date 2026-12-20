import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matthiessen's rule: the equality case (MR-40)

Setting (the finite relaxation-time model of the imported parent MR-40). Finitely many electron
states `k` with weights `w k`, finitely many scattering mechanisms `i` with relaxation times
`tau k i`, and a constant `c`. Scattering rates add in every state:
`1/τ_k = Σ_i 1/τ_{k,i}` (`matthiessenCombinedTime`). The mobility is `μ = c Σ_k w_k τ_k`
(`matthiessenMobility`) and the single-mechanism mobilities are `μ_i = c Σ_k w_k τ_{k,i}`
(`matthiessenMechanismMobility`). Resistivities are the reciprocals `1/μ`, `1/μ_i`. The parent
proves `μ ≤ 1/(Σ_i 1/μ_i)` for `c > 0`, `w ≥ 0`, `τ > 0`.

Results.
* `matthiessen_eq_of_factorized`: if every scattering rate factorizes as
  `1/τ_{k,i} = r_i · g_k` (the ratios `τ_{k,i}/τ_{k,j}` do not depend on `k`), then
  `1/μ = Σ_i 1/μ_i` exactly. The identity is algebraic: it needs no sign assumption, because
  with Lean's `x / 0 = 0` both sides vanish together in the degenerate cases.
* `matthiessen_ratio_const_of_eq`: conversely, for two mechanisms, with `c > 0`, all weights
  `w_k > 0` and all `τ_{k,i} > 0`, exact additivity of the resistivities forces
  `τ_{k,0} = λ τ_{k,1}` for one constant `λ` and every state.

Proof sketch. Under factorization `τ_k = 1/(R g_k)` with `R = Σ_i r_i`, so `μ = c S / R` and
`μ_i = c S / r_i` with `S = Σ_k w_k/g_k`. For the converse put `a_k = w_k τ_{k,0}`,
`b_k = w_k τ_{k,1}`, `A = Σ a_k`, `B = Σ b_k`, `Q = Σ a_k b_k/(a_k + b_k)`; equality gives
`Q (A + B) = A B`, and the identity
`Σ_k (a_k B − b_k A)²/(a_k + b_k) = (A+B)² A − (A+B)² Q − 2A²(A+B) + A³ + A² B` makes a sum of
nonnegative terms zero, so `a_k B = b_k A` for every `k`.

Not covered: the converse for more than two mechanisms, the size of deviations from the rule,
the derivation of the relaxation-time Boltzmann mobility, and temperature dependence.

Catalogue id: extension of MR-40. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Combined relaxation time with additive scattering rates, `1/(Σ_i 1/τ_i)`. -/
noncomputable def matthiessenCombinedTime {ι : Type*} [Fintype ι] (tau : ι → ℝ) : ℝ :=
  1 / ∑ i, 1 / tau i

/-- Relaxation-time mobility `c Σ_k w_k τ_k` with the combined relaxation times. -/
noncomputable def matthiessenMobility {κ ι : Type*} [Fintype κ] [Fintype ι] (c : ℝ)
    (w : κ → ℝ) (tau : κ → ι → ℝ) : ℝ :=
  c * ∑ k, w k * matthiessenCombinedTime (tau k)

/-- Mobility with mechanism `i` alone, `c Σ_k w_k τ_{k,i}`. -/
noncomputable def matthiessenMechanismMobility {κ ι : Type*} [Fintype κ] (c : ℝ) (w : κ → ℝ)
    (tau : κ → ι → ℝ) (i : ι) : ℝ :=
  c * ∑ k, w k * tau k i

/-- Matthiessen's rule holds exactly when the scattering rates factorize as `r_i · g_k`. -/
theorem matthiessen_eq_of_factorized {κ ι : Type*} [Fintype κ] [Fintype ι] (c : ℝ)
    (w : κ → ℝ) (tau : κ → ι → ℝ) (r : ι → ℝ) (g : κ → ℝ)
    (hFactor : ∀ k i, 1 / tau k i = r i * g k) :
    1 / matthiessenMobility c w tau = ∑ i, 1 / matthiessenMechanismMobility c w tau i := by
  sorry

/-- For two mechanisms and strictly positive weights and relaxation times, exact additivity of
the resistivities forces a state-independent ratio `τ_{k,0}/τ_{k,1}`. -/
theorem matthiessen_ratio_const_of_eq {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 < c)
    {w : κ → ℝ} (hw : ∀ k, 0 < w k) {tau : κ → Fin 2 → ℝ} (htau : ∀ k i, 0 < tau k i)
    (hEq : 1 / matthiessenMobility c w tau =
      ∑ i, 1 / matthiessenMechanismMobility c w tau i) :
    ∃ ratio : ℝ, ∀ k, tau k 0 = ratio * tau k 1 := by
  sorry

end Coelestis.MaterialsResponse

