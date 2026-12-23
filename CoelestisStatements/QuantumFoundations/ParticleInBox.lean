import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QM-28 · Particle in a box: eigenfunctions, energies and orthonormality

Theory: a nonrelativistic particle of mass `m` confined to the interval `[0, L]` by infinitely
high walls obeys the time-independent Schrödinger equation `-ħ²/(2m) ψ'' = E ψ` with Dirichlet
conditions `ψ(0) = ψ(L) = 0`. The stationary states are
`ψ_n(x) = √(2/L) sin(nπx/L)`, `n = 1, 2, …`, with energies `E_n = n²π²ħ²/(2mL²)`, and they are
orthonormal in `L²(0, L)`.

Setting and assumptions: one dimension; box length `L > 0` and mass `m > 0` are explicit
hypotheses; `ħ` is any real constant. Derivatives are classical, inner products are real
interval integrals over `[0, L]` (the eigenfunctions are real).
Version: the explicit solutions; that they solve the eigenvalue problem, meet the boundary
conditions, and are orthonormal.
Proof sketch: differentiate twice; for orthonormality write
`2 sin a sin b = cos(a - b) - cos(a + b)` and integrate `cos(kπx/L)` over `[0, L]`, which gives
`L` for `k = 0` and `sin(kπ) L/(kπ) = 0` for every other integer `k`.
Not covered: completeness of the `ψ_n` in `L²(0, L)`, the fact that there are no other
eigenfunctions, self-adjointness of the Dirichlet Laplacian, higher dimensions.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Real intervalIntegral

/-- Box eigenfunction `ψ_n(x) = √(2/L) sin(nπx/L)`. -/
noncomputable def boxState (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * Real.sin (n * π * x / L)

/-- Box energy `E_n = n²π²ħ²/(2mL²)`. -/
noncomputable def boxEnergy (ħ m L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * L ^ 2)

/-- The box states solve the Schrödinger eigenvalue equation `-ħ²/(2m) ψ_n'' = E_n ψ_n` at every
point and satisfy the Dirichlet conditions `ψ_n(0) = ψ_n(L) = 0`. -/
theorem boxState_eigen {ħ m L : ℝ} (hL : 0 < L) (hm : 0 < m) (n : ℕ) :
    (∀ x, -(ħ ^ 2 / (2 * m)) * deriv (deriv (boxState L n)) x =
        boxEnergy ħ m L n * boxState L n x) ∧
      boxState L n 0 = 0 ∧ boxState L n L = 0 := by
  sorry

/-- Orthonormality: for `n, n' ≥ 1`, `∫₀ᴸ ψ_n ψ_n' dx = δ_{n n'}`. -/
theorem boxState_orthonormal {L : ℝ} (hL : 0 < L) {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    ∫ x in (0 : ℝ)..L, boxState L n x * boxState L n' x = if n = n' then 1 else 0 := by
  sorry

end Coelestis.QuantumFoundations
