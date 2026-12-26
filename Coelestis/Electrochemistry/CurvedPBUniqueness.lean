import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Coelestis.Electrochemistry.PlanarPBProfile

/-!
# EC-08 · Uniqueness for one-dimensional Poisson–Boltzmann problems with monotone ion charge

**Theory.** Planar, cylindrical and spherical double layers all have the form
`(a(x) u')' = a(x) g(x, u)` with `a(x) = 1, x, x²`. The function `g` is minus the ionic charge
density in reduced units. It is strictly increasing in the potential for every mixture of point
ions (`pbIonSource`) and for the Bikerman lattice-gas correction (`bikermanSource`).

**Assumptions.** `a > 0` on `[x₀, x₁]`, `x₀ < x₁`, `g x` strictly increasing for each `x`, both
functions solve the equation on the closed interval, and the products of the differences of
potential and field have the sign `≥ 0` at the inner wall and `≤ 0` at the outer wall. Dirichlet
and Neumann data give equality. Robin data `u' = β u + γ` at `x₀`, `u' = -β' u + γ'` at `x₁`
with `β, β' ≥ 0` give the signs.

**Proof sketch.** With `w = u - v`, the function `F = w · (a u' - a v')` has derivative
`a w'² + a w (g u - g v) ≥ 0`, so it is monotone. The boundary signs force `F = 0`; then its
derivative vanishes and strict monotonicity gives `w = 0`.

`pb_robin_wrong_sign` shows that the sign of the Robin coefficient cannot be dropped.

**Not covered.** Existence, unbounded domains, several space dimensions.
Catalogue id: EC-08 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Set

/-- Reduced Poisson–Boltzmann source of a mixture of point ions with valences `z i` and
bulk weights `c i`: minus the charge density `Σ zᵢ cᵢ exp(-zᵢ ψ)`. -/
noncomputable def pbIonSource {ι : Type*} [Fintype ι] (z c : ι → ℝ) (ψ : ℝ) : ℝ :=
  ∑ i, -(z i * c i * Real.exp (-(z i * ψ)))

/-- Reduced source of the symmetric Bikerman (lattice-gas) model with packing fraction `ν`. -/
noncomputable def bikermanSource (ν ψ : ℝ) : ℝ :=
  Real.sinh ψ / (1 - ν + ν * Real.cosh ψ)

/-- Two solutions of `(a u')' = a g(x, u)` on `[x₀, x₁]` coincide when the boundary products of
the differences have the dissipative signs. -/
theorem monotoneFlux_unique {x₀ x₁ : ℝ} (hx : x₀ < x₁) (a : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (u v p q : ℝ → ℝ) (hWeight : ∀ x ∈ Icc x₀ x₁, 0 < a x)
    (hMono : ∀ x ∈ Icc x₀ x₁, StrictMono (g x))
    (hu : ∀ x ∈ Icc x₀ x₁, HasDerivAt u (p x) x)
    (hv : ∀ x ∈ Icc x₀ x₁, HasDerivAt v (q x) x)
    (hEqU : ∀ x ∈ Icc x₀ x₁, HasDerivAt (fun y => a y * p y) (a x * g x (u x)) x)
    (hEqV : ∀ x ∈ Icc x₀ x₁, HasDerivAt (fun y => a y * q y) (a x * g x (v x)) x)
    (hInner : 0 ≤ (u x₀ - v x₀) * (p x₀ - q x₀))
    (hOuter : (u x₁ - v x₁) * (p x₁ - q x₁) ≤ 0) :
    ∀ x ∈ Icc x₀ x₁, u x = v x := by
  have hF : ∀ x ∈ Icc x₀ x₁,
      HasDerivAt (fun y => (u y - v y) * (a y * p y - a y * q y))
        ((p x - q x) * (a x * p x - a x * q x) +
          (u x - v x) * (a x * g x (u x) - a x * g x (v x))) x := by
    intro x hxI
    exact ((hu x hxI).sub (hv x hxI)).mul ((hEqU x hxI).sub (hEqV x hxI))
  have hProd : ∀ x ∈ Icc x₀ x₁, 0 ≤ (u x - v x) * (g x (u x) - g x (v x)) := by
    intro x hxI
    rcases le_total (u x) (v x) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr ((hMono x hxI).monotone h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ((hMono x hxI).monotone h))
  have hNonneg : ∀ x ∈ Icc x₀ x₁, 0 ≤ (p x - q x) * (a x * p x - a x * q x) +
      (u x - v x) * (a x * g x (u x) - a x * g x (v x)) := by
    intro x hxI
    have h1 : 0 ≤ a x * (p x - q x) ^ 2 := mul_nonneg (hWeight x hxI).le (sq_nonneg _)
    have h2 := mul_nonneg (hWeight x hxI).le (hProd x hxI)
    have h3 : (p x - q x) * (a x * p x - a x * q x) +
        (u x - v x) * (a x * g x (u x) - a x * g x (v x)) =
        a x * (p x - q x) ^ 2 + a x * ((u x - v x) * (g x (u x) - g x (v x))) := by ring
    rw [h3]
    exact add_nonneg h1 h2
  have hFMono : MonotoneOn (fun y => (u y - v y) * (a y * p y - a y * q y)) (Icc x₀ x₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ x₁) ?_ ?_ ?_
    · intro x hxI
      exact (hF x hxI).continuousAt.continuousWithinAt
    · intro x hxI
      exact (hF x (interior_subset hxI)).differentiableAt.differentiableWithinAt
    · intro x hxI
      rw [(hF x (interior_subset hxI)).deriv]
      exact hNonneg x (interior_subset hxI)
  have hMem₀ : x₀ ∈ Icc x₀ x₁ := left_mem_Icc.mpr hx.le
  have hMem₁ : x₁ ∈ Icc x₀ x₁ := right_mem_Icc.mpr hx.le
  have hStart : 0 ≤ (u x₀ - v x₀) * (a x₀ * p x₀ - a x₀ * q x₀) := by
    have h := mul_nonneg (hWeight x₀ hMem₀).le hInner
    have h' : (u x₀ - v x₀) * (a x₀ * p x₀ - a x₀ * q x₀) =
        a x₀ * ((u x₀ - v x₀) * (p x₀ - q x₀)) := by ring
    rw [h']
    exact h
  have hEnd : (u x₁ - v x₁) * (a x₁ * p x₁ - a x₁ * q x₁) ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (hWeight x₁ hMem₁).le hOuter
    have h' : (u x₁ - v x₁) * (a x₁ * p x₁ - a x₁ * q x₁) =
        a x₁ * ((u x₁ - v x₁) * (p x₁ - q x₁)) := by ring
    rw [h']
    exact h
  have hZero : ∀ x ∈ Icc x₀ x₁, (u x - v x) * (a x * p x - a x * q x) = 0 := by
    intro x hxI
    have h1 : (u x₀ - v x₀) * (a x₀ * p x₀ - a x₀ * q x₀) ≤
        (u x - v x) * (a x * p x - a x * q x) := hFMono hMem₀ hxI hxI.1
    have h2 : (u x - v x) * (a x * p x - a x * q x) ≤
        (u x₁ - v x₁) * (a x₁ * p x₁ - a x₁ * q x₁) := hFMono hxI hMem₁ hxI.2
    linarith
  intro x hxI
  by_contra hNe
  have hConst : HasDerivWithinAt (fun y => (u y - v y) * (a y * p y - a y * q y)) 0
      (Icc x₀ x₁) x :=
    (hasDerivWithinAt_const x (Icc x₀ x₁) (0 : ℝ)).congr (fun y hy => hZero y hy) (hZero x hxI)
  have hDeriv := UniqueDiffWithinAt.eq_deriv (Icc x₀ x₁) (uniqueDiffOn_Icc hx x hxI)
    (hF x hxI).hasDerivWithinAt hConst
  have hStrict : 0 < (u x - v x) * (g x (u x) - g x (v x)) := by
    rcases lt_or_gt_of_ne hNe with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hMono x hxI h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hMono x hxI h))
  have h1 : 0 ≤ a x * (p x - q x) ^ 2 := mul_nonneg (hWeight x hxI).le (sq_nonneg _)
  have h2 := mul_pos (hWeight x hxI) hStrict
  have h3 : (p x - q x) * (a x * p x - a x * q x) +
      (u x - v x) * (a x * g x (u x) - a x * g x (v x)) =
      a x * (p x - q x) ^ 2 + a x * ((u x - v x) * (g x (u x) - g x (v x))) := by ring
  rw [h3] at hDeriv
  linarith

/-- The point-ion source is strictly increasing as soon as one charged species is present. -/
theorem pbIonSource_strictMono {ι : Type*} [Fintype ι] {z c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hCharged : ∃ i, z i ≠ 0 ∧ 0 < c i) : StrictMono (pbIonSource z c) := by
  have hTerm : ∀ (k s t : ℝ), k ≠ 0 → s < t →
      -(k * Real.exp (-(k * s))) < -(k * Real.exp (-(k * t))) := by
    intro k s t hk hst
    rcases lt_or_gt_of_ne hk with h | h
    · have hE : Real.exp (-(k * s)) < Real.exp (-(k * t)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
    · have hE : Real.exp (-(k * t)) < Real.exp (-(k * s)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
  intro s t hst
  obtain ⟨j, hj, hcj⟩ := hCharged
  unfold pbIonSource
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases hz : z i = 0
    · simp [hz]
    · have h := mul_le_mul_of_nonneg_left (hTerm (z i) s t hz hst).le (hc i)
      nlinarith [h]
  · have h := mul_lt_mul_of_pos_left (hTerm (z j) s t hj hst) hcj
    nlinarith [h]

/-- The Bikerman source is strictly increasing for every packing fraction `0 ≤ ν ≤ 1`. -/
theorem bikermanSource_strictMono {ν : ℝ} (hν : 0 ≤ ν) (hν' : ν ≤ 1) :
    StrictMono (bikermanSource ν) := by
  intro s t hst
  have hDen : ∀ y : ℝ, 0 < 1 - ν + ν * Real.cosh y := by
    intro y
    nlinarith [Real.one_le_cosh y]
  unfold bikermanSource
  rw [div_lt_div_iff₀ (hDen s) (hDen t)]
  have h1 : 0 < Real.sinh t - Real.sinh s := sub_pos.mpr (Real.sinh_lt_sinh.mpr hst)
  have h2 : 0 < Real.sinh (t - s) := Real.sinh_pos_iff.mpr (sub_pos.mpr hst)
  have h3 := Real.sinh_sub t s
  have h4 : Real.sinh t * (1 - ν + ν * Real.cosh s) - Real.sinh s * (1 - ν + ν * Real.cosh t) =
      (1 - ν) * (Real.sinh t - Real.sinh s) + ν * Real.sinh (t - s) := by
    rw [h3]
    ring
  have h5 : 0 < (1 - ν) * (Real.sinh t - Real.sinh s) + ν * Real.sinh (t - s) := by
    rcases eq_or_lt_of_le hν with h | h
    · rw [← h]
      simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hν') h1.le) (mul_pos h h2)
  linarith

/-- With a Robin coefficient of the wrong sign at the inner wall uniqueness fails: besides the
zero potential there is a nonzero planar solution on `[0, 1]` with the same homogeneous data. -/
theorem pb_robin_wrong_sign :
    ∃ (β γ : ℝ) (ψ dψ : ℝ → ℝ), β < 0 ∧ 0 < γ ∧ ψ 0 ≠ 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (dψ x) x ∧
        HasDerivAt dψ (1 ^ 2 * Real.sinh (ψ x)) x) ∧
      dψ 0 = β * ψ 0 ∧ dψ 1 = -γ * ψ 1 := by
  have hg : |(1 / 2 : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> norm_num
  have hSol := (planarPB_solution (κ := 1) (g := 1 / 2) one_pos hg).1
  have hQ : ∀ x : ℝ, 0 ≤ x →
      0 < (1 / 2 : ℝ) * Real.exp (-1 * x) ∧ (1 / 2 : ℝ) * Real.exp (-1 * x) < 1 := by
    intro x hx
    have h1 := Real.exp_pos (-1 * x)
    have h2 : Real.exp (-1 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith
  have hPos : ∀ x : ℝ, 0 ≤ x → 0 < planarPBPotential 1 (1 / 2) x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hQ x hx
    have h3 : Real.log (1 - 1 / 2 * Real.exp (-1 * x)) <
        Real.log (1 + 1 / 2 * Real.exp (-1 * x)) :=
      Real.log_lt_log (by linarith) (by linarith)
    simp only [planarPBPotential]
    linarith
  have hNeg : ∀ x : ℝ, 0 ≤ x → planarPBField 1 (1 / 2) x < 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hQ x hx
    simp only [planarPBField]
    refine div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  have h0 := hPos 0 le_rfl
  have h1 := hPos 1 zero_le_one
  refine ⟨planarPBField 1 (1 / 2) 0 / planarPBPotential 1 (1 / 2) 0,
    -(planarPBField 1 (1 / 2) 1 / planarPBPotential 1 (1 / 2) 1),
    planarPBPotential 1 (1 / 2), planarPBField 1 (1 / 2),
    div_neg_of_neg_of_pos (hNeg 0 le_rfl) h0,
    neg_pos.mpr (div_neg_of_neg_of_pos (hNeg 1 zero_le_one) h1), h0.ne', ?_, ?_, ?_⟩
  · intro x hx
    exact hSol x hx.1
  · rw [div_mul_cancel₀ _ h0.ne']
  · rw [neg_neg, div_mul_cancel₀ _ h1.ne']

end Coelestis.Electrochemistry
