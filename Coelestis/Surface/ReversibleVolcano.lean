import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Coelestis.Surface.ReversibleSabatierCycle

/-!
# SF-07 · The volcano optimum of the reversible two-step cycle

**Theory.** `x` is the reduced binding descriptor. Both steps follow linear free-energy relations
and share the thermodynamics of the intermediate: with transfer coefficients `α, β`,
`kf₁ = A e^{α x}`, `kb₁ = A' e^{-(1-α) x}`, `kf₂ = B e^{-β x}`, `kb₂ = B' e^{(1-β) x}`.
The product `(kf₁/kb₁)(kf₂/kb₂) = A B/(A' B')` does not depend on `x`, as the overall reaction
free energy requires. The turnover is `reversibleTurnover` (SF-22), derived there from the site
balance; no maximum-barrier rule is used.

**Result.** If `A' B' < A B` (net forward affinity) and the exponents allow growth on both sides,
`(0 < β ∨ α < 1) ∧ (0 < α ∨ β < 1)`, the turnover has a unique global maximum in `x`. For
`α, β ∈ [0, 1]` the condition excludes only `(α, β) = (1, 0)` and `(0, 1)`; at `(1, 0)` the
turnover is strictly increasing and there is no optimum (`reversible_no_optimum`).

**Proof sketch.** `(A B - A' B')/r` equals
`B' e^{(1-α)x} + A e^{βx} + B e^{-αx} + A' e^{-(1-β)x}`, a sum of exponentials with positive
weights and exponents of both signs. Such a sum is continuous, tends to infinity at both ends,
and satisfies the strict midpoint inequality.

**Not covered.** Competitive adsorption, lateral interactions, the origin of the linear relations.
Catalogue id: SF-07 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Filter Topology

/-- Turnover of the reversible cycle along a linear free-energy family. -/
noncomputable def volcanoTurnover (A A' B B' α β x : ℝ) : ℝ :=
  reversibleTurnover (A * Real.exp (α * x)) (A' * Real.exp (-((1 - α) * x)))
    (B * Real.exp (-(β * x))) (B' * Real.exp ((1 - β) * x))

/-- A positive combination of exponentials with exponents of both signs has a unique global
minimum point. -/
theorem expSum_unique_min {ι : Type*} [Fintype ι] (w s : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hUp : ∃ i, 0 < s i) (hDown : ∃ i, s i < 0) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
      ∑ i, w i * Real.exp (s i * x₀) < ∑ i, w i * Real.exp (s i * x) := by
  let f : ℝ → ℝ := fun x => ∑ i, w i * Real.exp (s i * x)
  have hCont : Continuous f := by
    show Continuous fun x : ℝ => ∑ i, w i * Real.exp (s i * x)
    fun_prop
  have hTerm : ∀ (i : ι) (x : ℝ), w i * Real.exp (s i * x) ≤ f x := fun i x =>
    Finset.single_le_sum (f := fun j => w j * Real.exp (s j * x))
      (fun j _ => mul_nonneg (hw j).le (Real.exp_pos _).le) (Finset.mem_univ i)
  obtain ⟨i, hi⟩ := hUp
  obtain ⟨j, hj⟩ := hDown
  have hTop : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono (hTerm i) ?_
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hi)).const_mul_atTop (hw i)
  have hBot : Tendsto f atBot atTop := by
    refine tendsto_atTop_mono (hTerm j) ?_
    exact (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atBot_of_neg hj)).const_mul_atTop (hw j)
  have hLim : Tendsto f (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_sup.mpr ⟨hBot, hTop⟩
  obtain ⟨x₀, hx₀⟩ := hCont.exists_forall_le hLim
  refine ⟨x₀, fun x hx => ?_⟩
  have hMidTerm : ∀ k : ι, 2 * (w k * Real.exp (s k * ((x + x₀) / 2))) ≤
      w k * Real.exp (s k * x) + w k * Real.exp (s k * x₀) := by
    intro k
    have hx' : Real.exp (s k * x) = Real.exp (s k * x / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hx₀' : Real.exp (s k * x₀) = Real.exp (s k * x₀ / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hm : Real.exp (s k * ((x + x₀) / 2)) =
        Real.exp (s k * x / 2) * Real.exp (s k * x₀ / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hx', hx₀', hm]
    have h := mul_nonneg (hw k).le
      (sq_nonneg (Real.exp (s k * x / 2) - Real.exp (s k * x₀ / 2)))
    nlinarith [h]
  have hMidStrict : 2 * (w i * Real.exp (s i * ((x + x₀) / 2))) <
      w i * Real.exp (s i * x) + w i * Real.exp (s i * x₀) := by
    have hx' : Real.exp (s i * x) = Real.exp (s i * x / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hx₀' : Real.exp (s i * x₀) = Real.exp (s i * x₀ / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hm : Real.exp (s i * ((x + x₀) / 2)) =
        Real.exp (s i * x / 2) * Real.exp (s i * x₀ / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hne : Real.exp (s i * x / 2) - Real.exp (s i * x₀ / 2) ≠ 0 := by
      intro h
      have h1 : s i * x / 2 = s i * x₀ / 2 := Real.exp_injective (sub_eq_zero.mp h)
      have h2 : s i * x = s i * x₀ := by linarith
      exact hx (mul_left_cancel₀ hi.ne' h2)
    rw [hx', hx₀', hm]
    have h := mul_pos (hw i) (pow_pos (abs_pos.mpr hne) 2)
    rw [sq_abs] at h
    nlinarith [h]
  have hSum : 2 * f ((x + x₀) / 2) < f x + f x₀ := by
    show 2 * ∑ k, w k * Real.exp (s k * ((x + x₀) / 2)) <
      ∑ k, w k * Real.exp (s k * x) + ∑ k, w k * Real.exp (s k * x₀)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun k _ => hMidTerm k) ⟨i, Finset.mem_univ i, hMidStrict⟩
  have hMin := hx₀ ((x + x₀) / 2)
  show f x₀ < f x
  linarith

/-- The reciprocal turnover is a positive combination of four exponentials. -/
theorem volcanoTurnover_eq (A A' B B' α β x : ℝ) :
    volcanoTurnover A A' B B' α β x = (A * B - A' * B') /
      (B' * Real.exp ((1 - α) * x) + A * Real.exp (β * x) + B * Real.exp (-(α * x)) +
        A' * Real.exp (-((1 - β) * x))) := by
  have hE : Real.exp ((α - β) * x) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp (α * x) * Real.exp (-(β * x)) = Real.exp ((α - β) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-((1 - α) * x)) * Real.exp ((1 - β) * x) = Real.exp ((α - β) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp ((1 - α) * x) * Real.exp ((α - β) * x) = Real.exp ((1 - β) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (β * x) * Real.exp ((α - β) * x) = Real.exp (α * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : Real.exp (-(α * x)) * Real.exp ((α - β) * x) = Real.exp (-(β * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : Real.exp (-((1 - β) * x)) * Real.exp ((α - β) * x) =
      Real.exp (-((1 - α) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold volcanoTurnover reversibleTurnover
  have hNum : A * Real.exp (α * x) * (B * Real.exp (-(β * x))) -
      A' * Real.exp (-((1 - α) * x)) * (B' * Real.exp ((1 - β) * x)) =
      (A * B - A' * B') * Real.exp ((α - β) * x) := by
    linear_combination (A * B) * h1 - (A' * B') * h2
  have hDen : A * Real.exp (α * x) + A' * Real.exp (-((1 - α) * x)) +
      B * Real.exp (-(β * x)) + B' * Real.exp ((1 - β) * x) =
      (B' * Real.exp ((1 - α) * x) + A * Real.exp (β * x) + B * Real.exp (-(α * x)) +
        A' * Real.exp (-((1 - β) * x))) * Real.exp ((α - β) * x) := by
    linear_combination -B' * h3 - A * h4 - B * h5 - A' * h6
  rw [hNum, hDen, mul_div_mul_right _ _ hE]

/-- **Volcano for the full reversible cycle.** -/
theorem reversible_volcano_unique_max {A A' B B' α β : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hB : 0 < B) (hB' : 0 < B') (hAffinity : A' * B' < A * B)
    (hUp : 0 < β ∨ α < 1) (hDown : 0 < α ∨ β < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
      volcanoTurnover A A' B B' α β x < volcanoTurnover A A' B B' α β x₀ := by
  have hUp' : ∃ i : Fin 4, 0 < (![1 - α, β, -α, -(1 - β)] : Fin 4 → ℝ) i := by
    rcases hUp with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨0, by simpa using h⟩
  have hDown' : ∃ i : Fin 4, (![1 - α, β, -α, -(1 - β)] : Fin 4 → ℝ) i < 0 := by
    rcases hDown with h | h
    · exact ⟨2, by simpa using h⟩
    · refine ⟨3, ?_⟩
      show -(1 - β) < 0
      linarith
  have hw : ∀ i : Fin 4, 0 < (![B', A, B, A'] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i
    · exact hB'
    · exact hA
    · exact hB
    · exact hA'
  obtain ⟨x₀, hx₀⟩ := expSum_unique_min _ _ hw hUp' hDown'
  have hSum : ∀ x : ℝ, ∑ i : Fin 4, (![B', A, B, A'] : Fin 4 → ℝ) i *
      Real.exp ((![1 - α, β, -α, -(1 - β)] : Fin 4 → ℝ) i * x) =
      B' * Real.exp ((1 - α) * x) + A * Real.exp (β * x) + B * Real.exp (-(α * x)) +
        A' * Real.exp (-((1 - β) * x)) := by
    intro x
    rw [Fin.sum_univ_four]
    show B' * Real.exp ((1 - α) * x) + A * Real.exp (β * x) + B * Real.exp (-α * x) +
      A' * Real.exp (-(1 - β) * x) = _
    rw [neg_mul, neg_mul]
  refine ⟨x₀, fun x hx => ?_⟩
  have h := hx₀ x hx
  rw [hSum, hSum] at h
  rw [volcanoTurnover_eq, volcanoTurnover_eq]
  exact div_lt_div_of_pos_left (sub_pos.mpr hAffinity) (by positivity) h

/-- At `α = 1`, `β = 0` the turnover increases with `x` and no optimum exists. -/
theorem reversible_no_optimum {A A' B B' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hB : 0 < B) (hB' : 0 < B') (hAffinity : A' * B' < A * B) :
    StrictMono (volcanoTurnover A A' B B' 1 0) := by
  intro x y hxy
  rw [volcanoTurnover_eq, volcanoTurnover_eq]
  have hE : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  have hForm : ∀ t : ℝ, B' * Real.exp ((1 - 1) * t) + A * Real.exp (0 * t) +
      B * Real.exp (-(1 * t)) + A' * Real.exp (-((1 - 0) * t)) =
      B' + A + (B + A') * Real.exp (-t) := by
    intro t
    simp only [sub_self, zero_mul, Real.exp_zero, sub_zero, one_mul, mul_one]
    ring
  rw [hForm, hForm]
  have hy := Real.exp_pos (-y)
  refine div_lt_div_of_pos_left (sub_pos.mpr hAffinity) (by positivity) ?_
  nlinarith [mul_lt_mul_of_pos_left hE (add_pos hB hA')]

end Coelestis.Surface
