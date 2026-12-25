import Coelestis.ExcitedStates.LandauZenerExact

/-!
Tests for ES-09 (exact Landau–Zener formula).

* Non-vacuity: a normalized scattering solution exists for `ħ = 1`, `α = 2`, `V = 1`, so the
  hypotheses of `landauZener_survival_exact` hold together; the explicit integral solution
  solves the scaled equations for `g = 1`.
* Known answers: the kernel at `r = 1` is `e^{−1/4}`; the integral `A(t)` vanishes at `t = 0`;
  for `ħ = 1`, `α = 2`, `V = 1` the survival probability is `e^{−π}`; with `ħ = 2`, `α = −1`,
  `V = 1` it is `e^{−π}` as well (`2π · 1 / (2 · 1)`).
-/

set_option autoImplicit false

namespace CoelestisTest.ExcitedStates

open Complex Filter Topology
open scoped Real
open Coelestis.ExcitedStates

/-- Known answer: `G(1) = 1^{iδ} e^{−1/4} = e^{−1/4}`. -/
example : lzKernel 3 1 = cexp (-1 / 4) := by
  simp [lzKernel]

/-- Known answer: `A(0) = ∫ (e⁰ − 1) G(r)/r dr = 0`. -/
example : lzExactA 1 0 = 0 := by
  simp [lzExactA]

/-- The explicit solution solves the scaled equations with `g = 1`. -/
example : IsLandauZenerSolution 1 2 1 (lzExactSol₁ 1) (lzExactSol₂ 1) :=
  lzExact_isSolution 1 one_ne_zero

/-- Non-vacuity and known answer: for `ħ = 1`, `α = 2`, `V = 1` a scattering solution exists
and its survival probability tends to `e^{−π}`. -/
example : ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution 1 2 1 c₁ c₂ ∧
    ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1 ∧ Tendsto c₂ atBot (𝓝 0) ∧
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-π))) := by
  obtain ⟨c₁, c₂, hSol, hNorm, hIn⟩ :=
    landauZener_exists_scattering (hbar := 1) (alpha := 2) (V := 1) one_ne_zero two_ne_zero
  refine ⟨c₁, c₂, hSol, hNorm, hIn, ?_⟩
  have h := (landauZener_survival_exact one_pos two_ne_zero hSol hNorm hIn).2
  norm_num at h
  exact h

/-- Known answer with negative sweep and `ħ ≠ 1`: `ħ = 2`, `α = −1`, `V = 1` gives `e^{−π}`. -/
example {c₁ c₂ : ℝ → ℂ} (hSol : IsLandauZenerSolution 2 (-1) 1 c₁ c₂)
    (hNorm : ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 = 1) (hIn : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => ‖c₁ t‖ ^ 2) atTop (𝓝 (Real.exp (-π))) := by
  have h := (landauZener_survival_exact two_pos (by norm_num) hSol hNorm hIn).2
  norm_num at h
  exact h

/-- Global existence applies: data `(0, 1)` at `t₀ = 3` for `ħ = 1`, `α = 2`, `V = 1`. -/
example : ∃ c₁ c₂ : ℝ → ℂ, IsLandauZenerSolution 1 2 1 c₁ c₂ ∧ c₁ 3 = 0 ∧ c₂ 3 = 1 :=
  landauZener_exists_solution one_ne_zero two_ne_zero 3 0 1

end CoelestisTest.ExcitedStates
