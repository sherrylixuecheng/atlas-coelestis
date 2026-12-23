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
# Matthiessen's rule: the equality case (MR-39)

Setting (the finite relaxation-time model of the imported parent MR-39). Finitely many electron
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

Catalogue id: extension of MR-39. Written by Claude Opus 5.5 medium.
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
  have hTau : ∀ k i, tau k i = 1 / (r i * g k) := fun k i => by
    rw [← hFactor k i, one_div_one_div]
  have hComb : ∀ k, matthiessenCombinedTime (tau k) = 1 / ((∑ i, r i) * g k) := by
    intro k
    unfold matthiessenCombinedTime
    rw [Finset.sum_mul]
    simp only [hFactor]
  have hMu : matthiessenMobility c w tau = c * (∑ k, w k / g k) / ∑ i, r i := by
    unfold matthiessenMobility
    simp only [hComb]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hMuI : ∀ i, matthiessenMechanismMobility c w tau i = c * (∑ k, w k / g k) / r i := by
    intro i
    unfold matthiessenMechanismMobility
    simp only [hTau]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hMu, one_div_div]
  simp only [hMuI, one_div_div]
  rw [Finset.sum_div]

/-- For two mechanisms and strictly positive weights and relaxation times, exact additivity of
the resistivities forces a state-independent ratio `τ_{k,0}/τ_{k,1}`. -/
theorem matthiessen_ratio_const_of_eq {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 < c)
    {w : κ → ℝ} (hw : ∀ k, 0 < w k) {tau : κ → Fin 2 → ℝ} (htau : ∀ k i, 0 < tau k i)
    (hEq : 1 / matthiessenMobility c w tau =
      ∑ i, 1 / matthiessenMechanismMobility c w tau i) :
    ∃ ratio : ℝ, ∀ k, tau k 0 = ratio * tau k 1 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨0, fun k => (IsEmpty.false k).elim⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ k, w k * tau k 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ k, w k * tau k 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ k, (w k * tau k 0) * (w k * tau k 1) /
      (w k * tau k 0 + w k * tau k 1) := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hA]
    exact Finset.sum_pos (fun k _ => mul_pos (hw k) (htau k 0)) Finset.univ_nonempty
  have hBpos : 0 < B := by
    rw [hB]
    exact Finset.sum_pos (fun k _ => mul_pos (hw k) (htau k 1)) Finset.univ_nonempty
  have hQpos : 0 < Q := by
    rw [hQ]
    refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    have h0 := mul_pos (hw k) (htau k 0)
    have h1 := mul_pos (hw k) (htau k 1)
    exact div_pos (mul_pos h0 h1) (add_pos h0 h1)
  have hTerm : ∀ k, w k * matthiessenCombinedTime (tau k) =
      (w k * tau k 0) * (w k * tau k 1) / (w k * tau k 0 + w k * tau k 1) := by
    intro k
    have h0 := htau k 0
    have h1 := htau k 1
    have hwk := hw k
    unfold matthiessenCombinedTime
    rw [Fin.sum_univ_two, div_add_div _ _ h0.ne' h1.ne', one_div_div, ← mul_div_assoc,
      div_eq_div_iff (show (0 : ℝ) < 1 * tau k 1 + tau k 0 * 1 by linarith).ne'
        (add_pos (mul_pos hwk h0) (mul_pos hwk h1)).ne']
    ring
  have hMu : matthiessenMobility c w tau = c * Q := by
    rw [hQ]
    unfold matthiessenMobility
    simp only [hTerm]
  have hMu0 : matthiessenMechanismMobility c w tau 0 = c * A := by
    unfold matthiessenMechanismMobility
    rw [hA]
  have hMu1 : matthiessenMechanismMobility c w tau 1 = c * B := by
    unfold matthiessenMechanismMobility
    rw [hB]
  rw [hMu, Fin.sum_univ_two, hMu0, hMu1] at hEq
  have hcA : c * A ≠ 0 := (mul_pos hc hApos).ne'
  have hcB : c * B ≠ 0 := (mul_pos hc hBpos).ne'
  have hcQ : c * Q ≠ 0 := (mul_pos hc hQpos).ne'
  rw [div_add_div _ _ hcA hcB, div_eq_div_iff hcQ (mul_ne_zero hcA hcB)] at hEq
  have hQAB : Q * (A + B) = A * B := by
    have h2 : c ^ 2 * (Q * (A + B)) = c ^ 2 * (A * B) := by
      linear_combination (-1 : ℝ) * hEq
    exact mul_left_cancel₀ (pow_ne_zero 2 hc.ne') h2
  have hT : ∀ k, (w k * tau k 0 * B - w k * tau k 1 * A) ^ 2 /
      (w k * tau k 0 + w k * tau k 1) =
      (A + B) ^ 2 * (w k * tau k 0) -
        (A + B) ^ 2 * ((w k * tau k 0) * (w k * tau k 1) / (w k * tau k 0 + w k * tau k 1)) -
        2 * A * (A + B) * (w k * tau k 0) + A ^ 2 * (w k * tau k 0) +
        A ^ 2 * (w k * tau k 1) := by
    intro k
    have hs : (w k * tau k 0 + w k * tau k 1) * (w k * tau k 0 + w k * tau k 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (add_pos (mul_pos (hw k) (htau k 0)) (mul_pos (hw k) (htau k 1))).ne'
    linear_combination (w k * tau k 0 * B ^ 2 + w k * tau k 1 * A ^ 2) * hs
  have hSum : ∑ k, (w k * tau k 0 * B - w k * tau k 1 * A) ^ 2 /
      (w k * tau k 0 + w k * tau k 1) = 0 := by
    rw [Finset.sum_congr rfl (fun k _ => hT k)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hA, ← hB, ← hQ]
    linear_combination (-(A + B)) * hQAB
  have hNonneg : ∀ k ∈ Finset.univ, 0 ≤ (w k * tau k 0 * B - w k * tau k 1 * A) ^ 2 /
      (w k * tau k 0 + w k * tau k 1) := fun k _ =>
    div_nonneg (sq_nonneg _) (add_pos (mul_pos (hw k) (htau k 0)) (mul_pos (hw k) (htau k 1))).le
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSum
  refine ⟨A / B, fun k => ?_⟩
  have hk := hZero k (Finset.mem_univ k)
  have hs : 0 < w k * tau k 0 + w k * tau k 1 :=
    add_pos (mul_pos (hw k) (htau k 0)) (mul_pos (hw k) (htau k 1))
  rcases div_eq_zero_iff.mp hk with hk | hk
  · have hlin : w k * tau k 0 * B - w k * tau k 1 * A = 0 := (pow_eq_zero_iff two_ne_zero).mp hk
    rw [div_mul_eq_mul_div, eq_div_iff hBpos.ne']
    exact mul_left_cancel₀ (hw k).ne' (by linear_combination hlin)
  · exact absurd hk hs.ne'

end Coelestis.MaterialsResponse
