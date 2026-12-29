import Coelestis.Spectroscopy.TRKLocalPotential

/-!
# Tests for SP-06 · TRK sum rule from a local potential and the canonical commutator

Model: the lowest three levels of the harmonic oscillator with `m = ω = 1`, `ħ = 2`, so that
`x = a + a†` and `p = i(a† − a)` truncated to levels `0, 1, 2`, after the diagonal phase change
`|2⟩ ↦ ((1 + i)/√2)|2⟩`, which makes every entry Gaussian-rational (`⟨2|x|1⟩ = 1 + i`).

1. **The hypotheses of `trk_sum_rule_of_local` hold together** (non-vacuity): `X`, `P` Hermitian,
   `V = X²/2` commutes with `X`, `P²/2 + V = diag(1, 3, 2)` (the truncated top level is shifted
   down from `5` to `2`), and `[X, P] = diag(2i, 2i, −4i)` acts as `iħ = 2i` on `|0⟩` and on
   `X|0⟩ = |1⟩`, while it fails on `|2⟩`, as the trace forces (SP-06.3).
2. **Known answer**: `f₁ = 1`, `f₂ = 0` from level `0`, and `⟨0|[X,[H,X]]|0⟩ = ħ²/m = 4`.
3. **The canonical commutator is needed on `X|g⟩` too**: at the reference level `1` the
   commutator acts as `iħ` on `|1⟩` but `X|1⟩` has a `|2⟩` component, where it does not; there
   `Σ_{n≠1} f_n = −2 ≠ 1` (both terms are emission terms, `f₀ = f₂ = −1`).
4. **Counterexample for dropping `hTRK`** is `trk_sum_rule_fails_without_hTRK` in the module.
5. **Continuum model**: on constants `H` reduces to the local potential; the constant wave function
   meets the regularity hypotheses and gives `[x,[H,x]]1 = ħ²/m = 2` for `m = 1/2`, `ħ = 1`.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy.Test
open Matrix Coelestis.Response

/-- Phase-rotated truncated oscillator position, `m = ω = 1`, `ħ = 2`. -/
private def hoX : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1 - Complex.I; 0, 1 + Complex.I, 0]

/-- Phase-rotated truncated oscillator momentum, `m = ω = 1`, `ħ = 2`. -/
private def hoP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0; Complex.I, 0, -1 - Complex.I; 0, -1 + Complex.I, 0]

/-- Harmonic potential `V = X²/2`. -/
private noncomputable def hoV : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 2 : ℝ) : ℂ) • (hoX * hoX)

private def hoE : Fin 3 → ℝ := ![1, 3, 2]

private theorem hoX_herm : hoX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hoX, conjTranspose_apply, Complex.ext_iff]

private theorem hoP_herm : hoP.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hoP, conjTranspose_apply, Complex.ext_iff]

private theorem hoV_local : hoV * hoX = hoX * hoV := by
  simp only [hoV, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]

private theorem hoHam : diagonal (fun n => (hoE n : ℂ)) =
    ((1 / (2 * 1) : ℝ) : ℂ) • (hoP * hoP) + hoV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hoV, hoP, hoX, hoE, diagonal, Complex.ext_iff] <;>
    norm_num

/-- The commutator `[X, P] = diag(2i, 2i, −4i)`. -/
private theorem hoComm : ⁅hoX, hoP⁆ = diagonal ![2 * Complex.I, 2 * Complex.I, -4 * Complex.I] := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hoP, hoX, diagonal, Complex.ext_iff] <;> norm_num

private theorem hoCCR : ∀ i, ⁅hoX, hoP⁆ i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0 := by
  intro i; rw [hoComm, Matrix.one_apply]; fin_cases i <;> simp [diagonal, mul_comm]

private theorem hoCCRx : ∀ i, (⁅hoX, hoP⁆ * hoX) i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * hoX i 0 := by
  intro i; rw [hoComm]
  fin_cases i <;> simp [hoX, diagonal, Matrix.mul_apply, mul_comm]

/-- Test 1: the hypotheses of `trk_sum_rule_of_local` hold together at `g = 0`. -/
example : ∃ (e : Fin 3 → ℝ) (X P V : Matrix (Fin 3) (Fin 3) ℂ), X.IsHermitian ∧ P.IsHermitian ∧
    V * X = X * V ∧ diagonal (fun n => (e n : ℂ)) = ((1 / (2 * 1) : ℝ) : ℂ) • (P * P) + V ∧
    (∀ i, ⁅X, P⁆ i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0) ∧
    (∀ i, (⁅X, P⁆ * X) i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * X i 0) :=
  ⟨hoE, hoX, hoP, hoV, hoX_herm, hoP_herm, hoV_local, hoHam, hoCCR, hoCCRx⟩

/-- Test 2a: known oscillator strengths from level `0`: `f₁ = 1`, `f₂ = 0`. -/
example : oscillatorStrength 1 2 hoE hoX 0 1 = 1 ∧ oscillatorStrength 1 2 hoE hoX 0 2 = 0 := by
  constructor
  · simp [oscillatorStrength, hoE, hoX, Complex.normSq_apply]; norm_num
  · simp [oscillatorStrength, hoX]

/-- Test 2b: the derived double-commutator value is `ħ²/m = 4`, and the sum rule gives `1`. -/
example : ⁅hoX, ⁅diagonal (fun n => (hoE n : ℂ)), hoX⁆⁆ 0 0 = 4 ∧
    ∑ n ∈ Finset.univ.erase (0 : Fin 3), oscillatorStrength 1 2 hoE hoX 0 n = 1 := by
  have h := doubleCommutator_apply_self_of_local 1 2 one_ne_zero hoE hoX hoP hoV hoX_herm hoP_herm
    hoV_local hoHam 0 hoCCR hoCCRx
  refine ⟨by rw [h]; norm_num, ?_⟩
  exact trk_sum_rule_of_local 1 2 one_ne_zero two_ne_zero hoE hoX hoP hoV hoX_herm hoP_herm
    hoV_local hoHam 0 hoCCR hoCCRx

/-- Test 3: at the reference level `1` the condition on `X|1⟩` fails, and so does the sum rule:
`Σ_{n≠1} f_n = −2`. -/
example : (⁅hoX, hoP⁆ * hoX) 2 1 ≠ (Complex.I * ((2 : ℝ) : ℂ)) * hoX 2 1 ∧
    ∑ n ∈ Finset.univ.erase (1 : Fin 3), oscillatorStrength 1 2 hoE hoX 1 n = -2 := by
  constructor
  · rw [hoComm]
    simp [hoX, diagonal, Matrix.mul_apply, Complex.ext_iff]
    norm_num
  · have huniv : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [oscillatorStrength, hoE, hoX, Complex.normSq_apply]
    norm_num

/-! ### Continuum model -/

/-- Known answer for the definitions: on a constant wave function the kinetic term vanishes and
`H` acts as the local potential, `(H c)(r) = V(r) c`; `x` multiplies by `r`. -/
example (m ħ : ℝ) (V : ℝ → ℂ) (c : ℂ) (r : ℝ) :
    schrodingerOp m ħ V (fun _ => c) r = V r * c ∧ positionOp (fun _ => c) r = (r : ℂ) * c := by
  constructor
  · simp [schrodingerOp]
  · rfl

/-- Non-vacuity and known value: the constant wave function satisfies the regularity hypotheses,
and with `m = 1/2`, `ħ = 1` and an arbitrary local potential the double commutator is the constant
`ħ²/m = 2`. -/
example (V : ℝ → ℂ) (r : ℝ) :
    (positionOp (schrodingerOp (1 / 2) 1 V (positionOp fun _ => (1 : ℂ)) -
        positionOp (schrodingerOp (1 / 2) 1 V fun _ => (1 : ℂ))) -
      (schrodingerOp (1 / 2) 1 V (positionOp (positionOp fun _ => (1 : ℂ))) -
        positionOp (schrodingerOp (1 / 2) 1 V (positionOp fun _ => (1 : ℂ))))) r = 2 := by
  rw [doubleCommutator_schrodinger (1 / 2) 1 V _ (differentiable_const _)
    (by simp only [deriv_const']; exact differentiable_const _)]
  norm_num

end Coelestis.Spectroscopy.Test
