import Mathlib.Analysis.Convex.Deriv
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
Catalogue id: SF-07 (extension). Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Filter Topology

/-- Turnover of the reversible cycle along a linear free-energy family. -/
noncomputable def volcanoTurnover (A A' B B' α β x : ℝ) : ℝ :=
  reversibleTurnover (A * Real.exp (α * x)) (A' * Real.exp (-((1 - α) * x)))
    (B * Real.exp (-(β * x))) (B' * Real.exp ((1 - β) * x))

set_option maxHeartbeats 2000000 in
/-- A positive combination of exponentials with exponents of both signs has a unique global
minimum point. -/
theorem expSum_unique_min {ι : Type*} [Fintype ι] (w s : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hUp : ∃ i, 0 < s i) (hDown : ∃ i, s i < 0) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
      ∑ i, w i * Real.exp (s i * x₀) < ∑ i, w i * Real.exp (s i * x) := by
  obtain ⟨i, hi⟩ := hUp
  obtain ⟨j, hj⟩ := hDown
  let total (x : ℝ) := ∑ k, w k * Real.exp (s k * x)
  have hSingle (k : ι) (x : ℝ) : w k * Real.exp (s k * x) ≤ total x :=
    Finset.single_le_sum (fun l _ => mul_nonneg (hw l).le (Real.exp_nonneg _)) (Finset.mem_univ k)
  have hTop : Tendsto total atTop atTop :=
    tendsto_atTop_mono (hSingle i)
      ((Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hi).mpr tendsto_id)).const_mul_atTop (hw i))
  have hBot : Tendsto total atBot atTop :=
    tendsto_atTop_mono (hSingle j)
      ((Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_neg hj).mpr tendsto_id)).const_mul_atTop (hw j))
  obtain ⟨b, hRight⟩ := eventually_atTop.mp (hTop.eventually (eventually_gt_atTop (total 0)))
  obtain ⟨a, hLeft⟩ := eventually_atBot.mp (hBot.eventually (eventually_gt_atTop (total 0)))
  let interval := Set.Icc (min a 0) (max b 0)
  have hZero : (0 : ℝ) ∈ interval := ⟨min_le_right _ _, le_max_right _ _⟩
  have hCont : Continuous total := by unfold total; fun_prop
  obtain ⟨x₀, hx₀, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hZero⟩ hCont.continuousOn
  have hGlobal : IsMinOn total Set.univ x₀ := by
    intro x _
    by_cases hx : x ∈ interval
    · exact hMin hx
    · have hOutside : total 0 < total x := by
        change ¬ (min a 0 ≤ x ∧ x ≤ max b 0) at hx
        by_cases hBelow : min a 0 ≤ x
        · have hAbove : max b 0 < x := lt_of_not_ge fun h => hx ⟨hBelow, h⟩
          exact hRight x ((le_max_left _ _).trans hAbove.le)
        · exact hLeft x ((le_of_not_ge hBelow).trans (min_le_left _ _))
      exact (hMin hZero).trans hOutside.le
  have hDeriv (x : ℝ) :
      HasDerivAt total (∑ k, (w k * s k) * Real.exp (s k * x)) x := by
    apply HasDerivAt.fun_sum
    intro k _
    convert (((hasDerivAt_id x).const_mul (s k)).exp).const_mul (w k) using 1
    · simp only [id_eq]
    · simp only [id_eq]
      ring
  have hDeriv2 (x : ℝ) :
      HasDerivAt (deriv total) (∑ k, (w k * s k ^ 2) * Real.exp (s k * x)) x := by
    rw [show deriv total = fun u => ∑ k, (w k * s k) * Real.exp (s k * u) from
      funext fun u => (hDeriv u).deriv]
    apply HasDerivAt.fun_sum
    intro k _
    convert (((hasDerivAt_id x).const_mul (s k)).exp).const_mul (w k * s k) using 1
    · simp only [id_eq]
    · simp only [id_eq]
      ring
  have hStrict : StrictConvexOn ℝ Set.univ total := by
    apply strictConvexOn_of_deriv2_pos' convex_univ hCont.continuousOn
    intro x _
    change 0 < deriv (deriv total) x
    rw [(hDeriv2 x).deriv]
    refine Finset.sum_pos' (fun k _ => by have := hw k; positivity) ⟨i, Finset.mem_univ i, ?_⟩
    have := hw i
    positivity
  refine ⟨x₀, fun x hx => ?_⟩
  change total x₀ < total x
  apply lt_of_le_of_ne (hGlobal (Set.mem_univ x))
  intro h
  have hOther : IsMinOn total Set.univ x := by
    intro y hy
    rw [← h]
    exact hGlobal hy
  exact hx (hStrict.eq_of_isMinOn hOther hGlobal (Set.mem_univ _) (Set.mem_univ _))

/-- The reciprocal turnover is a positive combination of four exponentials. -/
theorem volcanoTurnover_eq (A A' B B' α β x : ℝ) :
    volcanoTurnover A A' B B' α β x = (A * B - A' * B') /
      (B' * Real.exp ((1 - α) * x) + A * Real.exp (β * x) + B * Real.exp (-(α * x)) +
        A' * Real.exp (-((1 - β) * x))) := by
  let t := (β - α) * x
  let e := Real.exp t
  have he : e ≠ 0 := (Real.exp_pos _).ne'
  have hScale (u v : ℝ) (hv : t + u = v) : e * Real.exp u = Real.exp v := by
    rw [← hv, Real.exp_add]
  have hF₁ := hScale (α * x) (β * x) (by dsimp [t]; ring)
  have hB₁ := hScale (-((1 - α) * x)) (-((1 - β) * x)) (by dsimp [t]; ring)
  have hF₂ := hScale (-(β * x)) (-(α * x)) (by dsimp [t]; ring)
  have hB₂ := hScale ((1 - β) * x) ((1 - α) * x) (by dsimp [t]; ring)
  have hPairF : e * (Real.exp (α * x) * Real.exp (-(β * x))) = 1 := by
    rw [← Real.exp_add, hScale _ 0 (by dsimp [t]; ring), Real.exp_zero]
  have hPairB : e * (Real.exp (-((1 - α) * x)) * Real.exp ((1 - β) * x)) = 1 := by
    rw [← Real.exp_add, hScale _ 0 (by dsimp [t]; ring), Real.exp_zero]
  unfold volcanoTurnover reversibleTurnover
  rw [← mul_div_mul_left _ _ he]
  congr 1
  · calc
      _ = A * B * (e * (Real.exp (α * x) * Real.exp (-(β * x)))) -
            A' * B' * (e * (Real.exp (-((1 - α) * x)) * Real.exp ((1 - β) * x))) := by ring
      _ = _ := by rw [hPairF, hPairB, mul_one, mul_one]
  · calc
      _ = B' * (e * Real.exp ((1 - β) * x)) + A * (e * Real.exp (α * x)) +
            B * (e * Real.exp (-(β * x))) + A' * (e * Real.exp (-((1 - α) * x))) := by ring
      _ = _ := by rw [hB₂, hF₁, hF₂, hB₁]

set_option maxHeartbeats 2000000 in
/-- **Volcano for the full reversible cycle.** -/
theorem reversible_volcano_unique_max {A A' B B' α β : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hB : 0 < B) (hB' : 0 < B') (hAffinity : A' * B' < A * B)
    (hUp : 0 < β ∨ α < 1) (hDown : 0 < α ∨ β < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ →
      volcanoTurnover A A' B B' α β x < volcanoTurnover A A' B B' α β x₀ := by
  let w : Fin 4 → ℝ := ![B', A, B, A']
  let s : Fin 4 → ℝ := ![1 - α, β, -α, -(1 - β)]
  have hW : ∀ i : Fin 4, 0 < w i := by
    intro i
    fin_cases i
    · simpa [w] using hB'
    · simpa [w] using hA
    · simpa [w] using hB
    · simpa [w] using hA'
  have hPlus : ∃ i, 0 < s i := by
    rcases hUp with h | h
    · exact ⟨1, by simpa [s] using h⟩
    · exact ⟨0, by simpa [s] using sub_pos.mpr h⟩
  have hMinus : ∃ i, s i < 0 := by
    rcases hDown with h | h
    · exact ⟨2, by simpa [s] using neg_lt_zero.mpr h⟩
    · exact ⟨3, by simpa [s] using neg_lt_zero.mpr (sub_pos.mpr h)⟩
  obtain ⟨x₀, hx₀⟩ := expSum_unique_min w s hW hPlus hMinus
  refine ⟨x₀, fun x hx => ?_⟩
  rw [volcanoTurnover_eq, volcanoTurnover_eq]
  have hPositive : 0 < B' * Real.exp ((1 - α) * x₀) + A * Real.exp (β * x₀) +
      B * Real.exp (-(α * x₀)) + A' * Real.exp (-((1 - β) * x₀)) := by positivity
  apply div_lt_div_of_pos_left (sub_pos.mpr hAffinity) hPositive
  have hExponent (t : ℝ) : (β - 1) * t = -((1 - β) * t) := by ring
  simpa [Fin.sum_univ_four, w, s, neg_mul, add_assoc, ← hExponent] using hx₀ x hx

/-- At `α = 1`, `β = 0` the turnover increases with `x` and no optimum exists. -/
theorem reversible_no_optimum {A A' B B' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hB : 0 < B) (hB' : 0 < B') (hAffinity : A' * B' < A * B) :
    StrictMono (volcanoTurnover A A' B B' 1 0) := by
  intro x y hxy
  rw [volcanoTurnover_eq, volcanoTurnover_eq]
  simp only [sub_self, zero_mul, one_mul, sub_zero, Real.exp_zero, mul_one]
  have hPositive : 0 < B' + A + B * Real.exp (-y) + A' * Real.exp (-y) := by positivity
  apply div_lt_div_of_pos_left (sub_pos.mpr hAffinity) hPositive
  have hExp := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  exact add_lt_add (add_lt_add_right (mul_lt_mul_of_pos_left hExp hB) _) (mul_lt_mul_of_pos_left hExp hA')

end Coelestis.Surface
