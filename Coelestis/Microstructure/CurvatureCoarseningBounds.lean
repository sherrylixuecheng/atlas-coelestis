import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# MK-11 · Square-root growth for a reduced curvature-controlled length

Suppose a positive characteristic length has a growth law `L' = a(t) / L`, as
suggested by inverse-length curvature scaling with nonconserved dynamics.
A uniform positive lower bound and a finite upper bound on the effective
coefficient imply two-sided square-root bounds. The proof uses the derivative
of the squared length and the mean value theorem. The reduced growth law and
bounds on its coefficient are inputs, so this does not establish coarsening
of Allen–Cahn interfaces or a universal asymptotic prefactor. When a(t) tends to A, the reduced model
gives the explicit limit L(t)/√t → √(2A).
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- A bounded positive inverse-length growth coefficient gives two-sided parabolic bounds. -/
theorem curvature_coarsening_sqrt_bounds (L a : ℝ → ℝ) (aMin aMax t : ℝ)
    (ht : 0 ≤ t) (_haMin : 0 < aMin)
    (hL : ∀ s ∈ Set.Icc 0 t, 0 < L s)
    (ha : ∀ s ∈ Set.Icc 0 t, aMin ≤ a s ∧ a s ≤ aMax)
    (hGrowth : ∀ s ∈ Set.Icc 0 t, HasDerivAt L (a s / L s) s) :
    Real.sqrt (L 0 ^ 2 + 2 * aMin * t) ≤ L t ∧
      L t ≤ Real.sqrt (L 0 ^ 2 + 2 * aMax * t) := by
  have hleft : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hright : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have hdiff (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun s => L s ^ 2) (2 * a s) s := by
    convert (hGrowth s hs).pow 2 using 1
    field_simp [(hL s hs).ne']; ring
  have hshift (c s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun s => L s ^ 2 - 2 * c * s) (2 * a s - 2 * c) s := by
    simpa only [id_eq, mul_one, Pi.sub_def] using
      (hdiff s hs).sub ((hasDerivAt_id s).const_mul (2 * c))
  have hmono : MonotoneOn (fun s => L s ^ 2 - 2 * aMin * s) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs
      exact (hshift aMin s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hshift aMin s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem := interior_subset hs
      rw [(hshift aMin s hmem).deriv]
      linarith [(ha s hmem).1]
  have hanti : AntitoneOn (fun s => L s ^ 2 - 2 * aMax * s) (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro s hs
      exact (hshift aMax s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hshift aMax s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem := interior_subset hs
      rw [(hshift aMax s hmem).deriv]
      linarith [(ha s hmem).2]
  have hlo := hmono hleft hright ht
  have hhi := hanti hleft hright ht
  have hsqrt := Real.sqrt_sq (hL t hright).le
  constructor
  · rw [← hsqrt]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [← hsqrt]
    exact Real.sqrt_le_sqrt (by linarith)

open Filter Topology in
/-- For a converging effective coefficient the square-root law has an exact prefactor. -/
theorem curvature_coarsening_limit (L a : ℝ → ℝ) (A : ℝ)
    (hL : ∀ t ≥ 0, 0 < L t) (hd : ∀ t ≥ 0, HasDerivAt L (a t / L t) t)
    (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun t => L t / Real.sqrt t) atTop (𝓝 (Real.sqrt (2 * A))) := by
  let F := fun t => L t ^ 2 - 2 * A * t
  have hF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (2 * (a t - A)) t := by
    apply (((hd t ht).pow 2).sub (hasDerivAt_const_mul (2*A))).congr_deriv
    field_simp [(hL t ht).ne']
    ring
  have hlim : Tendsto (fun t => L t ^ 2 / t) atTop (𝓝 (2*A)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := Metric.tendsto_atTop.mp ha (ε/4) (by positivity)
    let u := max 0 s
    have hu : 0 ≤ u := le_max_left _ _
    obtain ⟨v,hv⟩ := Metric.tendsto_atTop.mp
      ((tendsto_const_nhds (x := F u)).div_atTop tendsto_id) (ε/2) (by positivity)
    refine ⟨max v (u+1), fun t ht => ?_⟩
    have hut : u < t := by linarith [le_max_right v (u+1)]
    have ht0 := hu.trans_lt hut
    obtain ⟨c,hc,h⟩ := exists_deriv_eq_slope F hut
      (fun x hx => (hF x (hu.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (hu.trans hx.1.le)).differentiableAt.differentiableWithinAt)
    rw [(hF c (hu.trans hc.1.le)).deriv, eq_div_iff (sub_pos.mpr hut).ne'] at h
    have hc' := hs c ((le_max_right 0 s).trans hc.1.le)
    have hv' := hv t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, abs_lt] at hc'
    change dist (F u / t) 0 < ε/2 at hv'
    rw [Real.dist_eq, sub_zero, abs_lt, lt_div_iff₀ ht0, div_lt_iff₀ ht0] at hv'
    rw [Real.dist_eq, abs_lt]
    have h₁ := mul_lt_mul_of_pos_right hc'.1 (sub_pos.mpr hut)
    have h₂ := mul_lt_mul_of_pos_right hc'.2 (sub_pos.mpr hut)
    change 2 * (a c - A) * (t-u) = (L t ^ 2 - 2*A*t) - F u at h
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht0]; nlinarith [mul_nonneg hε.le hu]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht0]; nlinarith [mul_nonneg hε.le hu]
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hL t ht).le]

end Coelestis.Microstructure
