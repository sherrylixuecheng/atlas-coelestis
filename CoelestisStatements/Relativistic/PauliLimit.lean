import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# RQ-05 · Nonrelativistic limit: Pauli equation and electron g = 2 (statement)

**Theory.** In the nonrelativistic limit the Dirac equation for a particle of charge `q` and
mass `m` in an electromagnetic field reduces to the Pauli equation for a two-component spinor,
`H_P = (σ·π)²/(2m) + qφ` with kinetic momentum `π = p − qA`. The Pauli identity
`(σ·a)(σ·b) = a·b + i σ·(a × b)`, applied to the non-commuting components of `π` with
`[πᵢ, πⱼ] = iħq Σₖ εᵢⱼₖ Bₖ`, gives `(σ·π)² = π² − ħq σ·B`. Hence
`H_P = π²/(2m) + qφ − μ·B` with spin magnetic moment `μ = g (q/(2m)) S`, `S = ħσ/2`, and
gyromagnetic factor `g = 2` exactly (Dirac 1928). For the electron, `q = −e` and the moment is
`μ = −(e/m) S`.

**Setting.** Purely algebraic. `A` is any ring with a `ℂ`-algebra structure, possibly
noncommutative: an algebra of operators (for example `n × n` complex matrices, or operators on a
function space). Vectors of operators are `Fin 3 → A` (index `0, 1, 2` is `x, y, z`); spinor
operators are `2 × 2` matrices over `A`, with `σ·a = [[a_z, a_x − i a_y], [a_x + i a_y, −a_z]]`
(`pauliDot`), so the Pauli matrices commute with `A` by construction. Real constants `m, q, ħ, c`
enter through `ℝ → ℂ`. Dot and cross products keep operator order (`opDot`, `opCross`).

**Assumptions** (explicit hypotheses, never in definitions).
* `hComm`: `π (k+1) π (k+2) − π (k+2) π (k+1) = iħq B k` for each `k : Fin 3` (indices mod 3), the
  cyclic form of `[πᵢ, πⱼ] = iħq Σₖ εᵢⱼₖ Bₖ`. For `π = p − qA` with `[xᵢ, pⱼ] = iħ δᵢⱼ` this holds
  with `B = ∇ × A`. The `B k` need not commute with anything; nothing about `p`, `A` or
  `∇ × A` is formalized, `π` and `B` are abstract elements of `A`.
* `m ≠ 0` wherever `1/(2m)` occurs; `ħ ≠ 0`, `q ≠ 0`, `B ≠ 0` for uniqueness of `g`.
* Small-component elimination: `(ψ, χ) : (Fin 2 → A)²` solves the block Dirac equation
  `[[mc² + qφ, c σ·π], [c σ·π, −mc² + qφ]] (ψ, χ) = (mc² + ε)(ψ, χ)`, and `R` is a left inverse of
  `ε + 2mc² − qφ` (the hypothesis that this operator is invertible, given as `R`).

**Statements.**
1. `pauliDot_mul_pauliDot`: the Pauli identity for noncommuting `a, b`.
2. `pauliDot_mul_self_of_comm`: `(σ·π)² = π·π − ħq σ·B` (sign derived: `i · iħq = −ħq`).
3. `pauliHamiltonian_eq`: `H_P = π²/(2m) + qφ − g (q/(2m)) S·B` with `g = 2`;
   `pauliZeeman_two`: that term is `−(qħ/(2m)) σ·B`.
4. `pauliHamiltonian_eq_zeeman_iff`: `g = 2` is the only gyromagnetic factor for which this form
   holds (given `m, ħ, q ≠ 0`, `B ≠ 0`).
5. `diracPauliBlock_largeComponent`: exact elimination of the small component,
   `χ = c R (σ·π) ψ` and `(ε − qφ) ψ = c² (σ·π) R (σ·π) ψ` with `R = (ε + 2mc² − qφ)⁻¹`.
6. Helpers: `pauliDot_smul`, `pauliDot_eq_zero_iff`.

**Not covered here.** The approximation step itself: replacing `R = (ε + 2mc² − qφ)⁻¹` by
`1/(2mc²)` when `|ε − qφ| ≪ mc²`, with an error estimate, which turns statement 5 into
`ε ψ = H_P ψ`. We state that reduction as the physical input and start from the leading-order
reduced Hamiltonian `(σ·π)²/(2m) + qφ`. Also not covered: higher orders in `1/c` (spin-orbit,
Darwin and mass-velocity terms; RQ-03, RQ-04), normalization of the two-component spinor, the
canonical commutation relations and the derivation of `[πᵢ, πⱼ]` from `B = ∇ × A`, QED
corrections to `g` (anomalous moment `(g − 2)/2 = α/(2π) + …`), and existence of solutions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Relativistic/PauliLimit.lean` under the same names.
-/

namespace Coelestis.Relativistic

open Matrix Complex

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `σ·a = Σᵢ σᵢ aᵢ` for `a : Fin 3 → A`, as a `2 × 2` matrix over `A` (standard Pauli matrices
`σ₁ = [[0,1],[1,0]]`, `σ₂ = [[0,−i],[i,0]]`, `σ₃ = [[1,0],[0,−1]]`; index `0, 1, 2` is `x, y, z`). -/
def pauliDot (a : Fin 3 → A) : Matrix (Fin 2) (Fin 2) A :=
  !![a 2, a 0 - Complex.I • a 1; a 0 + Complex.I • a 1, -a 2]

/-- Ordered dot product `a·b = Σᵢ aᵢ bᵢ` in a possibly noncommutative ring. -/
def opDot (a b : Fin 3 → A) : A := ∑ i, a i * b i

/-- Ordered cross product `(a × b)ₖ = Σᵢⱼ εᵢⱼₖ aᵢ bⱼ`, keeping `a` to the left of `b`. -/
def opCross (a b : Fin 3 → A) : Fin 3 → A :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Pauli Hamiltonian `H_P = (σ·π)²/(2m) + qφ` for kinetic momenta `π`, charge `q`, mass `m`
and scalar potential `φ`. -/
noncomputable def pauliHamiltonian (m q : ℝ) (π : Fin 3 → A) (φ : A) : Matrix (Fin 2) (Fin 2) A :=
  (2 * (m : ℂ))⁻¹ • (pauliDot π * pauliDot π) + scalar (Fin 2) ((q : ℂ) • φ)

/-- `S·B` with spin `S = ħσ/2`. -/
noncomputable def pauliSpinDot (ħ : ℝ) (B : Fin 3 → A) : Matrix (Fin 2) (Fin 2) A :=
  ((ħ : ℂ) / 2) • pauliDot B

/-- Spin Zeeman term `−μ·B` for the magnetic moment `μ = g (q/(2m)) S` with gyromagnetic
factor `g`. -/
noncomputable def pauliZeeman (g q m ħ : ℝ) (B : Fin 3 → A) : Matrix (Fin 2) (Fin 2) A :=
  -((g : ℂ) * q / (2 * m)) • pauliSpinDot ħ B

/-- Dirac Hamiltonian in the Dirac representation in `2 × 2` blocks, minimal coupling:
`[[mc² + qφ, c σ·π], [c σ·π, −mc² + qφ]]`, acting on `(ψ, χ)` (large and small component). -/
noncomputable def diracPauliBlock (m c q : ℝ) (π : Fin 3 → A) (φ : A) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  fromBlocks (scalar (Fin 2) (((m : ℂ) * c ^ 2) • 1 + (q : ℂ) • φ)) ((c : ℂ) • pauliDot π)
    ((c : ℂ) • pauliDot π) (scalar (Fin 2) (-((m : ℂ) * c ^ 2) • 1 + (q : ℂ) • φ))

/-- **Pauli identity** for operator-valued vectors: `(σ·a)(σ·b) = a·b + i σ·(a × b)`. -/
theorem pauliDot_mul_pauliDot (a b : Fin 3 → A) :
    pauliDot a * pauliDot b = scalar (Fin 2) (opDot a b) + Complex.I • pauliDot (opCross a b) := by
  sorry

/-- `σ·(z a) = z σ·a` for a complex scalar `z`. -/
theorem pauliDot_smul (z : ℂ) (a : Fin 3 → A) : pauliDot (z • a) = z • pauliDot a := by
  sorry

/-- `σ·a = 0` only for `a = 0`. -/
theorem pauliDot_eq_zero_iff (a : Fin 3 → A) : pauliDot a = 0 ↔ a = 0 := by
  sorry

/-- **Square of `σ·π`.** If `[πᵢ, πⱼ] = iħq Σₖ εᵢⱼₖ Bₖ` (stated for the cyclic pairs
`(k+1, k+2)`), then `(σ·π)² = π·π − ħq σ·B`. -/
theorem pauliDot_mul_self_of_comm (ħ q : ℝ) (π B : Fin 3 → A)
    (hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (Complex.I * ħ * q) • B k) :
    pauliDot π * pauliDot π = scalar (Fin 2) (opDot π π) - ((ħ : ℂ) * q) • pauliDot B := by
  sorry

/-- With `g = 2` the Zeeman term is `−(qħ/(2m)) σ·B`. -/
theorem pauliZeeman_two (q m ħ : ℝ) (B : Fin 3 → A) :
    pauliZeeman 2 q m ħ B = -((q : ℂ) * ħ / (2 * m)) • pauliDot B := by
  sorry

/-- **Pauli Hamiltonian.** Under the commutation relations,
`H_P = π²/(2m) + qφ − μ·B` with `μ = g (q/(2m)) S`, `S = ħσ/2` and `g = 2`. -/
theorem pauliHamiltonian_eq (m ħ q : ℝ) (π B : Fin 3 → A) (φ : A) (hm : m ≠ 0)
    (hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (Complex.I * ħ * q) • B k) :
    pauliHamiltonian m q π φ
      = scalar (Fin 2) ((2 * (m : ℂ))⁻¹ • opDot π π + (q : ℂ) • φ) + pauliZeeman 2 q m ħ B := by
  sorry

/-- **`g = 2` exactly.** For `m, ħ, q ≠ 0` and `B ≠ 0`, the Pauli Hamiltonian has the form
`π²/(2m) + qφ − g (q/(2m)) S·B` only for `g = 2`. -/
theorem pauliHamiltonian_eq_zeeman_iff (m ħ q g : ℝ) (π B : Fin 3 → A) (φ : A) (hm : m ≠ 0)
    (hħ : ħ ≠ 0) (hq : q ≠ 0) (hB : B ≠ 0)
    (hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (Complex.I * ħ * q) • B k) :
    pauliHamiltonian m q π φ
      = scalar (Fin 2) ((2 * (m : ℂ))⁻¹ • opDot π π + (q : ℂ) • φ) + pauliZeeman g q m ħ B
      ↔ g = 2 := by
  sorry

/-- **Elimination of the small component.** If `(ψ, χ)` solves the block Dirac equation at
`E = mc² + ε` and `R` is a left inverse of `ε + 2mc² − qφ`, then `χ = c R (σ·π) ψ` and
`(ε − qφ) ψ = c² (σ·π) R (σ·π) ψ`. -/
theorem diracPauliBlock_largeComponent (m c q ε : ℝ) (π : Fin 3 → A) (φ : A) (ψ χ : Fin 2 → A)
    (R : Matrix (Fin 2) (Fin 2) A)
    (hEig : diracPauliBlock m c q π φ *ᵥ Sum.elim ψ χ
      = ((m : ℂ) * c ^ 2 + ε) • Sum.elim ψ χ)
    (hInv : R * scalar (Fin 2) (((ε : ℂ) + 2 * (m * c ^ 2)) • 1 - (q : ℂ) • φ) = 1) :
    χ = (c : ℂ) • ((R * pauliDot π) *ᵥ ψ) ∧
      scalar (Fin 2) ((ε : ℂ) • 1 - (q : ℂ) • φ) *ᵥ ψ
        = ((c : ℂ) ^ 2) • ((pauliDot π * R * pauliDot π) *ᵥ ψ) := by
  sorry

end Coelestis.Relativistic
