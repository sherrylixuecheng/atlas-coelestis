import Coelestis.ParticlePhysics.AxialAnomalyTorusLLL

/-!
# Tests for the lowest Landau level on the torus (PP-10)

A witness that the hypotheses hold together (`K = 2π`, `Lₓ = L_y = 1`, one flux quantum), for
which the lowest Landau level is one-dimensional and the theta state lies in it; for two flux
quanta on the same torus the dimension is `2`. Known answers: the mode wavenumber
`k₁ = 2π/L_y`, the Gaussian exponent, the vanishing Fourier coefficients of the zero function,
and the Landau operator annihilating the zero function.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

/-- Flux quantization `K Lₓ L_y = 2πN` for `K = 2π`, unit torus, `N = 1`. -/
lemma unit_flux : 2 * Real.pi * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  push_cast; ring

/-- One flux quantum: the lowest Landau level is finite-dimensional of dimension `1`. -/
example : Module.finrank ℂ (torusLLL (2 * Real.pi) 1 1) = 1 :=
  (torusLLL_finrank (by positivity) one_pos 1 one_pos unit_flux).2

/-- Two flux quanta (`K = 4π`) on the unit torus give two states. -/
example : Module.finrank ℂ (torusLLL (2 * Real.pi * 2) 1 1) = 2 :=
  (torusLLL_finrank (by positivity) one_pos 2 two_pos (by push_cast; ring)).2

/-- The theta state of the witness lies in the torus space and is annihilated by `a`. -/
example : lllState (2 * Real.pi) 1 1 0 ∈ torusSpace (2 * Real.pi) 1 1 ∧
    ∀ x y : ℝ, landauLower (2 * Real.pi) (lllState (2 * Real.pi) 1 1 0) x y = 0 :=
  ⟨lllState_mem (by positivity) one_pos 1 one_pos unit_flux 0,
    lllState_lower (by positivity) one_pos 1 one_pos 0⟩

/-- The theta state is not identically zero. -/
example : lllState (2 * Real.pi) 1 1 0 ≠ 0 :=
  lllState_ne_zero (by positivity) one_pos 1 one_pos 0

/-- Known answer: `k₁ = 2π · 1 / L_y` on the unit circle is `2π`. -/
example : kMode 1 1 = 2 * Real.pi := by
  simp [kMode]

/-- Known answer: the Gaussian exponent `kx − Kx²/2` at `k = 2`, `K = 2`, `x = 1` is `1`. -/
example : gaussExponent 2 2 1 = 1 := by
  norm_num [gaussExponent]

/-- Known answer: every Fourier coefficient of the zero function vanishes. -/
example (Ly : ℝ) (n : ℤ) (x : ℝ) : modeCoeff Ly (fun _ _ => 0) n x = 0 := by
  simp [modeCoeff]

/-- Known answer: the lowering operator annihilates the zero function. -/
example (K x y : ℝ) : landauLower K (fun _ _ => 0) x y = 0 := by
  have hZero : Function.uncurry (fun (_ _ : ℝ) => (0 : ℂ)) = fun _ => 0 := rfl
  simp [landauLower, partialX, partialY, hZero]

end CoelestisTest.ParticlePhysics
