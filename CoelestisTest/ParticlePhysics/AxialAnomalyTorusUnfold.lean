import Coelestis.ParticlePhysics.AxialAnomalyTorusUnfold

/-!
# Tests for the magnetic-torus unfolding (PP-10)

* Non-vacuity: the hypotheses of `cell_lintegral_unfold` hold together for the unit torus with
  `K = 2π` (one flux quantum) and the zero wave function.
* Known answers: every Fourier coefficient of the zero function vanishes, so both sides of the
  unfolding identity are `0`; Parseval for the constant function `1` on `[0, 1]` gives `1`.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open MeasureTheory Set

/-- Flux quantization `K Lₓ L_y = 2πN` holds for `K = 2π`, `Lₓ = L_y = 1`, `N = 1`. -/
private theorem unitFlux : (2 * Real.pi) * 1 * 1 = 2 * Real.pi * ((1 : ℕ) : ℝ) := by simp

/-- Known answer: the Fourier coefficients of the zero function vanish. -/
example (Ly : ℝ) (n : ℤ) (x : ℝ) : modeCoeff Ly (fun _ _ => (0 : ℂ)) n x = 0 := by
  simp [modeCoeff]

/-- Non-vacuity: all hypotheses of the unfolding identity hold together, and for the zero
function both sides are `0`. -/
example : ∫⁻ p in torusCell 1 1, ‖(0 : ℝ → ℝ → ℂ) p.1 p.2‖ₑ ^ 2 =
    ENNReal.ofReal (1 : ℝ)⁻¹ *
      ∑ r : Fin 1, ∫⁻ x, ‖modeCoeff 1 (0 : ℝ → ℝ → ℂ) (r : ℤ) x‖ₑ ^ 2 :=
  cell_lintegral_unfold (K := 2 * Real.pi) one_pos one_pos 1 one_pos unitFlux
    (torusSpace (2 * Real.pi) 1 1).zero_mem

example : ∫⁻ p in torusCell 1 1, ‖(0 : ℝ → ℝ → ℂ) p.1 p.2‖ₑ ^ 2 = 0 := by simp

/-- Known answer for Parseval: the constant function `1` on a period `1` has
`Σₙ |c_n|² = 1 · ∫₀¹ 1 = 1`. -/
example : ∑' n : ℤ, ‖∫ t in (0 : ℝ)..1, phase (kMode 1 n) t * (fun _ => (1 : ℂ)) t‖ₑ ^ 2 = 1 := by
  rw [periodic_parseval one_pos continuous_const (fun _ => rfl)]
  simp

/-- The residue coefficient of the zero function is in `L²(ℝ)`, via `memLp_modeCoeff`. -/
example : MemLp (modeCoeff 1 (0 : ℝ → ℝ → ℂ) 0) 2 volume :=
  memLp_modeCoeff (K := 2 * Real.pi) one_pos one_pos 1 one_pos unitFlux
    (torusSpace (2 * Real.pi) 1 1).zero_mem 0

end Coelestis.ParticlePhysics
