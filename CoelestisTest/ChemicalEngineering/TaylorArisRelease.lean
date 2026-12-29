import Coelestis.ChemicalEngineering.TaylorArisRelease
import CoelestisTest.ChemicalEngineering.TaylorArisTransport

/-!
# Tests for the uniform zeroth moment from a uniform release (CE-12)

Witness: the time-shifted axial heat kernel `c(t, x, s) = G(t + 1, x)` with
`G(t, x) = exp(-x² / (4 t)) / √(4 π t)`, `a = 2`, `D = 1`, `U = 0` (so `κ = 1`). It is an exact
classical solution for `t > 0`, continuous up to `t = 0`, with the uniform, normalized initial
profile `f(x) = G(1, x)` and a Gaussian bound on `[0, T]`. So `TaylorArisAxialSolution` and
`TaylorArisUniformRelease` hold together. Known answers: `∫ c dx = 1` and the variance growth
rate `2`.

No witness with `U ≠ 0` is given: for the sheared flow the solution is a series in the radial
(Graetz-type) eigenfunctions of `∂ₛ (s ∂ₛ ·)` coupled through `u(s) ∂ₓ`, with no closed form of
the polynomial-times-Gaussian kind used here, and checking all fields of
`TaylorArisAxialSolution` for such a series (term-by-term differentiation, decay envelope) would
be a separate formalization.
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory Real
open scoped Topology

namespace Coelestis.ChemicalEngineering

open TaylorArisTransportTest

/-- Shifting time by one preserves every hypothesis of `TaylorArisAxialSolution`. -/
private lemma axial_shift {κ D : ℝ} {u : ℝ → ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) :
    TaylorArisAxialSolution κ D u (fun t => c (t + 1)) (fun t => ct (t + 1))
      (fun t => cx (t + 1)) (fun t => cxx (t + 1)) (fun t => cs (t + 1)) (fun t => cf (t + 1)) where
  hasDerivAt_t := fun t ht x s hs => by
    have h1 := h.hasDerivAt_t (t + 1) (by linarith) x s hs
    have h2 := h1.comp t ((hasDerivAt_id' t).add_const 1)
    simpa only [comp_def, mul_one] using h2
  hasDerivAt_x := fun t ht x s hs => h.hasDerivAt_x (t + 1) (by linarith) x s hs
  hasDerivAt_xx := fun t ht x s hs => h.hasDerivAt_xx (t + 1) (by linarith) x s hs
  hasDerivAt_s := fun t ht x s hs => h.hasDerivAt_s (t + 1) (by linarith) x s hs
  hasDerivAt_flux := fun t ht x s hs => h.hasDerivAt_flux (t + 1) (by linarith) x s hs
  cont := fun x => (h.cont x).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + 1, q.2)).continuousOn
    (fun q hq => mk_mem_prod (show (0 : ℝ) < q.1 + 1 by linarith [mem_Ioi.1 hq.1]) hq.2)
  cont_t := fun x => (h.cont_t x).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + 1, q.2)).continuousOn
    (fun q hq => mk_mem_prod (show (0 : ℝ) < q.1 + 1 by linarith [mem_Ioi.1 hq.1]) hq.2)
  cont_s := fun t ht x => h.cont_s (t + 1) (by linarith) x
  meas_t := fun t ht s hs => h.meas_t (t + 1) (by linarith) s hs
  meas_s := fun t ht s hs => h.meas_s (t + 1) (by linarith) s hs
  meas_flux := fun t ht s hs => h.meas_flux (t + 1) (by linarith) s hs
  pde := fun t ht x s hs => h.pde (t + 1) (by linarith) x s hs
  wall := fun t ht x => h.wall (t + 1) (by linarith) x
  envelope := fun T₁ T₂ hT₁ => by
    obtain ⟨g, hg, hb⟩ := h.envelope (T₁ + 1) (T₂ + 1) (by linarith)
    exact ⟨g, hg, fun t ht x => hb (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩

/-- The time-shifted heat kernel solves the transport equation with `a = 2`, `D = 1`, `U = 0`. -/
private lemma shifted_witness : TaylorArisAxialSolution (4 * 1 / 2 ^ 2) 1
    (fun s => 0 + taylorArisShear 0 s) (fun t => hk (t + 1)) (fun t => hkxx (t + 1))
    (fun t => hkx (t + 1)) (fun t => hkxx (t + 1)) (fun t => hz (t + 1)) (fun t => hz (t + 1)) :=
  axial_shift witness

/-- It is a uniform, normalized release of the profile `G(1, x)`. -/
private lemma shifted_release :
    TaylorArisUniformRelease (fun t => hk (t + 1)) (fun x => hk 1 x 0) where
  initial := fun x s _ => by
    show hk (0 + 1) x s = hk 1 x 0
    rw [zero_add]
    rfl
  mass := hk_mass one_pos 0
  cont := fun x q hq => by
    have hq1 : 0 < q.1 + 1 := by linarith [mem_Ici.1 hq.1]
    have h4 : 4 * (q.1 + 1) ≠ 0 := by positivity
    have hl : 4 * π * (q.1 + 1) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (fun q : ℝ × ℝ =>
      exp (-x ^ 2 / (4 * (q.1 + 1)) - log (4 * π * (q.1 + 1)) / 2)) q
    fun_prop (disch := assumption)
  envelope := fun T => by
    set M := max 1 (T + 1)
    set L := log (4 * π * 1) / 2
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hb : 0 < 1 / (4 * M) := by positivity
    refine ⟨fun x => exp (-(1 / (4 * M)) * x ^ 2) / exp L,
      (integrable_exp_neg_mul_sq hb).div_const _, fun t ht x s _ => ?_⟩
    have ht1 : 1 ≤ t + 1 := by linarith [ht.1]
    have htM : t + 1 ≤ M := (by linarith [ht.2] : t + 1 ≤ T + 1).trans (le_max_right _ _)
    show |hk (t + 1) x s| ≤ exp (-(1 / (4 * M)) * x ^ 2) / exp L
    rw [hk, abs_of_pos (exp_pos _), ← exp_sub]
    apply exp_le_exp.2
    have h1 : x ^ 2 / (4 * M) ≤ x ^ 2 / (4 * (t + 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
    have h2 : log (4 * π * 1) ≤ log (4 * π * (t + 1)) :=
      log_le_log (by positivity) (by nlinarith [pi_pos])
    have e1 : -(1 / (4 * M)) * x ^ 2 = -(x ^ 2 / (4 * M)) := by ring
    have e2 : -x ^ 2 / (4 * (t + 1)) = -(x ^ 2 / (4 * (t + 1))) := by ring
    rw [e1, e2]
    simp only [L]
    linarith

/-- Known answer: the released mass stays uniform and normalized. -/
example : ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, hk (t + 1) x s = 1 :=
  taylor_aris_uniform_mass_of_release (by norm_num) shifted_witness shifted_release

/-- Known answer: for the shifted heat kernel (no flow, `D = 1`) the axial variance grows at rate
`2 (D + a² U² / (48 D)) = 2`. -/
example : Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * hk (t + 1) x s) -
    (∫ s in (0 : ℝ)..1, ∫ x, x * hk (t + 1) x s) ^ 2) atTop (𝓝 2) := by
  have h := taylor_aris_variance_rate_of_release (a := 2) (D := 1) (U := 0) (by norm_num)
    one_pos shifted_witness shifted_release
  convert h using 2
  norm_num

end Coelestis.ChemicalEngineering
