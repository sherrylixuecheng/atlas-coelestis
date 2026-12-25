import Coelestis.SolidElectronic.EffectiveMassTaylorWindow

/-! Tests for `EffectiveMassTaylorWindow` (BS-09).

Dispersion `ε(x) = x² + x³`: stationary at `0`, curvature `ε''(0) = 2`, constant third derivative
`6`. Known answers: the quadratic envelope dispersion is `x²`, so at `p = 1` it equals `1` while
`ε(1) = 2`; the Taylor bound `6·1³/6 = 1` is attained.
Witness of the Bloch residual: two momentum modes `p = (-1, 1)`, a constant normalized Bloch
frame `u ≡ 1 ∈ ℂ` (Lipschitz constant `0`), a transfer potential `V(0) = 0`, `V(±2) = -4/3`, and
the envelope `f = (2, 1)`, which solves the projected eigen-equation with energy `-2/3`. -/

open Coelestis.SolidElectronic
open scoped InnerProductSpace

example :
    |envelopeDispersion (0 : ℝ) (iteratedDeriv 2 (fun x : ℝ => x ^ 3) 0) 1 - 1| ≤ 1 := by
  have h := effective_mass_taylor_cubic (fun x : ℝ => x ^ 3) 6 1 (by fun_prop)
    (by norm_num [deriv_pow])
    (by intro t ht; norm_num [iteratedDeriv_succ', deriv_pow])
  simpa using h

private noncomputable def emε : ℝ → ℝ := fun x => x ^ 2 + x ^ 3

private lemma emε_d1 : deriv emε = fun x => 2 * x + 3 * x ^ 2 := by
  funext x
  have h := (hasDerivAt_pow 2 x).add (hasDerivAt_pow 3 x)
  refine h.deriv.trans ?_
  norm_num

private lemma emε_d2 : deriv (fun x : ℝ => 2 * x + 3 * x ^ 2) = fun x => 2 + 6 * x := by
  funext x
  have h := ((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_pow 2 x).const_mul 3)
  refine h.deriv.trans ?_
  norm_num
  ring

private lemma emε_d3 : deriv (fun x : ℝ => 2 + 6 * x) = fun _ => 6 := by
  funext x
  have h := ((hasDerivAt_id x).const_mul 6).const_add 2
  refine h.deriv.trans ?_
  norm_num

private lemma emε_second : iteratedDeriv 2 emε 0 = 2 := by
  simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  rw [emε_d1, emε_d2]
  norm_num

private lemma emε_third (t : ℝ) : iteratedDeriv 3 emε t = 6 := by
  simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  rw [emε_d1, emε_d2, emε_d3]

private lemma emε_smooth : ContDiff ℝ 3 emε := by
  unfold emε; fun_prop

private lemma emε_stationary : deriv emε 0 = 0 := by
  rw [emε_d1]; norm_num

/-- Known answer: the quadratic envelope at `p = 1` is `1`, while `ε(1) = 2`. -/
example : envelopeDispersion (emε 0) (iteratedDeriv 2 emε 0) 1 = 1 ∧ emε 1 = 2 := by
  rw [emε_second]
  norm_num [envelopeDispersion, emε]

/-- Witness: the cubic Taylor bound at `p = 1` is attained, `|1 - 2| ≤ 6·1³/6`. -/
example : |envelopeDispersion (emε 0) (iteratedDeriv 2 emε 0) 1 - emε 1| ≤ 6 * |(1 : ℝ)| ^ 3 / 6 :=
  effective_mass_taylor_cubic emε 6 1 emε_smooth emε_stationary
    (fun t _ => by rw [emε_third]; norm_num)

private def emP : Fin 2 → ℝ := ![-1, 1]

private noncomputable def emV : ℝ → ℂ := fun x => if x = 0 then 0 else -4 / 3

private noncomputable def emF : Fin 2 → ℂ := ![2, 1]

private lemma emEigen : ∀ k, envelopeAction emP emε emV
    (fun k q => ⟪(fun _ : ℝ => (1 : ℂ)) (emP k), (fun _ : ℝ => (1 : ℂ)) (emP q)⟫_ℂ) emF k =
      ((-2 / 3 : ℝ) : ℂ) * emF k := by
  have hin : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 := by simp
  intro k
  fin_cases k <;>
    · simp only [envelopeAction, hin, Fin.sum_univ_two, emP, emV, emε, emF]
      norm_num

/-- Witness: all hypotheses of the Bloch residual estimate hold together. -/
example (k : Fin 2) :
    ‖envelopeAction emP (envelopeDispersion (emε 0) (iteratedDeriv 2 emε 0)) emV
        (fun _ _ => 1) emF k - ((-2 / 3 : ℝ) : ℂ) * emF k‖ ≤
      (6 * |emP k| ^ 3 / 6) * ‖emF k‖ +
        ∑ q, ‖emV (emP k - emP q)‖ * (((0 : NNReal) : ℝ) * |emP k - emP q|) * ‖emF q‖ :=
  effective_mass_bloch_cubic_residual emP emε emV emF (fun _ : ℝ => (1 : ℂ)) (by simp)
    (LipschitzWith.const 1) (-2 / 3) 6 emε_smooth emε_stationary
    (fun _ t _ => by rw [emε_third]; norm_num) emEigen k
