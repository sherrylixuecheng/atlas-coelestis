import Mathlib

/-!
# QF-08 · Continuation of the scalar two-point function

Given a common connected domain of holomorphy in the invariant z = t²−r²
containing −1, equality at equal times for all positive radii forces the
same analytic representative and the same limits from a common side.
This assumes scalar invariant dependence and analyticity, without deriving
the Wightman tube theorem, distributional boundary values or freeness.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

/-- Accumulation along the negative real ray suffices. -/
theorem equal_time_scalar_continuation {U : Set ℂ} {F G : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F U) (hg : AnalyticOnNhd ℂ G U)
    (hc : IsPreconnected U) (h : (-1 : ℂ) ∈ U)
    (he : ∀ r : ℝ, 0 < r → F (-(r : ℂ)^2) = G (-(r : ℂ)^2)) :
    EqOn F G U := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg hc h
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := 1 + ε / 2
  have ha : 1 < a := by dsimp [a]; linarith
  refine ⟨-(a : ℂ), ⟨?_, ?_⟩, ?_⟩
  · simpa [← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ a by linarith)] using
      he (Real.sqrt a) (Real.sqrt_pos.2 (by linarith))
  · change -(a : ℂ) ≠ -1
    simpa using (show (a : ℂ) ≠ 1 by exact_mod_cast ha.ne')
  · rw [dist_neg_neg, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : 1 - a < 0)]
    dsimp [a]; linarith

/-- Take a common approach inside the domain. -/
theorem scalar_continuation_boundary {U : Set ℂ} {F G : ℂ → ℂ}
    (he : EqOn F G U) {z : ℕ → ℂ} (hz : ∀ᶠ n in atTop, z n ∈ U)
    {a b : ℂ} (ha : Tendsto (fun n => F (z n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => G (z n)) atTop (𝓝 b)) : a = b := by
  exact tendsto_nhds_unique (ha.congr' (hz.mono fun _ hn => he hn)) hb

/-- The continuation statement is reflexive when both representatives coincide. -/
theorem equal_time_scalar_continuation_self {U : Set ℂ} {F : ℂ → ℂ} :
    EqOn F F U := by
  intro z hz
  rfl

end Coelestis.QuantumFieldTheory
