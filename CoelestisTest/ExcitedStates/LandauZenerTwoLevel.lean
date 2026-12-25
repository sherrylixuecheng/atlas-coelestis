import Coelestis.ExcitedStates.LandauZenerTwoLevel

/-!
Tests for ES-09 (Landau–Zener two-level equations).

* Non-vacuity: for zero coupling, `c₁ = e^{−iθ(t)}`, `c₂ = 0` solves the Landau–Zener equations
  for every `ħ ≠ 0` and `α`, so `IsLandauZenerSolution` is satisfiable; the conservation and
  uniqueness theorems then apply to it.
* Known answers: `θ(1) = 1/2` for `ħ = 1, α = 2`; the total population of the zero-coupling
  solution is 1; the weak-coupling limit for `ħ = 1, α = 2, V = 1` is `π`.
-/

set_option autoImplicit false

namespace CoelestisTest.ExcitedStates

open Complex Filter Topology
open scoped Real
open Coelestis.ExcitedStates

/-- Known answer for the dynamical phase: `θ(1) = 2 · 1² / (4 · 1) = 1/2`. -/
example : lzPhase 1 2 1 = 1 / 2 := by
  norm_num [lzPhase]

/-- Zero-coupling solution: the first diabatic state with its dynamical phase. -/
theorem zeroCoupling_isSolution {hbar : ℝ} (hHbar : hbar ≠ 0) (alpha : ℝ) :
    IsLandauZenerSolution hbar alpha 0 (fun t => cexp (-(I * lzPhase hbar alpha t)))
      (fun _ => 0) := by
  intro t
  have hH : (hbar : ℂ) ≠ 0 := by exact_mod_cast hHbar
  refine ⟨?_, ?_⟩
  · have hId : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have hθ := ((hId.pow 2).const_mul (alpha : ℂ)).div_const (4 * (hbar : ℂ))
    have h := (hθ.const_mul I).neg.cexp
    refine h.congr_deriv ?_
    simp only [lzPhase, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Complex.ofReal_zero,
      zero_mul, add_zero]
    field_simp
    ring
  · simpa using hasDerivAt_const t (0 : ℂ)

/-- Known answer: the zero-coupling solution has unit total population at every time. -/
example {hbar : ℝ} (hHbar : hbar ≠ 0) (alpha t : ℝ) :
    ‖cexp (-(I * lzPhase hbar alpha t))‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
  rw [landauZener_norm_conserved (zeroCoupling_isSolution hHbar alpha) 0 t]
  simp [lzPhase]

/-- The uniqueness theorem applies: a solution agreeing with the zero-coupling one at `t = 0`
is that solution. -/
example {hbar alpha : ℝ} (hHbar : hbar ≠ 0) {d₁ d₂ : ℝ → ℂ}
    (hSolD : IsLandauZenerSolution hbar alpha 0 d₁ d₂) (hInit₁ : d₁ 0 = 1) (hInit₂ : d₂ 0 = 0) :
    d₂ = fun _ => 0 := by
  have h := landauZener_unique (zeroCoupling_isSolution hHbar alpha) hSolD 0
    (by simp [lzPhase, hInit₁]) hInit₂.symm
  exact h.2.symm

/-- Known answer: for `ħ = 1`, `α = 2`, `V = 1` the weak-coupling transition probability is `π`. -/
example : Tendsto (fun ε : ℝ => ‖lzFirstOrderAmplitude 1 2 1 ε‖ ^ 2) (𝓝[>] 0) (𝓝 π) := by
  have h := landauZener_firstOrder_transitionProbability (hbar := 1) (alpha := 2) one_pos
    two_ne_zero 1
  norm_num at h
  exact h

end CoelestisTest.ExcitedStates
