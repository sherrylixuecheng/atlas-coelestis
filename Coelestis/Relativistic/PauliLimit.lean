import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# RQ-05 · Nonrelativistic limit: Pauli equation and electron g = 2 (proof)

Proofs of the statements in `CoelestisStatements/Relativistic/PauliLimit.lean`, under the same
names. Catalogue id RQ-05.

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

**Proof sketch.** (1) Entrywise expansion of the `2 × 2` product; Complex scalars commute with
`A`, so `module` closes each entry. (2) `opCross π π = iħq B` by `hComm` at `k = 0, 1, 2`, and
`i · iħq = −ħq`. (3) Substitute (2), distribute `1/(2m)` and compare the coefficient
`(1/(2m)) ħq = g (q/(2m)) (ħ/2)` at `g = 2`. (4) Subtracting the two forms leaves
`((g − 2) qħ/(4m)) σ·B = 0`; `σ·B ≠ 0` because `σ·B = 0` forces `B_z = 0` and `2 B_x = 0`,
`i B_y = 0`. (5) The lower row gives `(ε + 2mc² − qφ) χ = c (σ·π) ψ`; apply `R`, then substitute
into the upper row `(ε − qφ) ψ = c (σ·π) χ`.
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
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDot, opDot, opCross, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add, smul_smul] <;>
    module

/-- `σ·(z a) = z σ·a` for a complex scalar `z`. -/
theorem pauliDot_smul (z : ℂ) (a : Fin 3 → A) : pauliDot (z • a) = z • pauliDot a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliDot, smul_sub, smul_add, smul_smul, mul_comm]

/-- `σ·a = 0` only for `a = 0`. -/
theorem pauliDot_eq_zero_iff (a : Fin 3 → A) : pauliDot a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h00 : a 2 = 0 := by simpa [pauliDot] using congrFun (congrFun h 0) 0
    have h01 : a 0 - Complex.I • a 1 = 0 := by simpa [pauliDot] using congrFun (congrFun h 0) 1
    have h10 : a 0 + Complex.I • a 1 = 0 := by simpa [pauliDot] using congrFun (congrFun h 1) 0
    have h0 : a 0 = 0 := by
      have h2 : (2 : ℂ) • a 0 = 0 := by
        rw [two_smul]
        calc a 0 + a 0 = (a 0 - Complex.I • a 1) + (a 0 + Complex.I • a 1) := by abel
          _ = 0 := by rw [h01, h10, add_zero]
      simpa using h2
    have h1 : a 1 = 0 := by
      rw [h0, zero_add] at h10; simpa using h10
    ext k; fin_cases k <;> simp [h0, h1, h00]
  · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp [pauliDot]

/-- **Square of `σ·π`.** If `[πᵢ, πⱼ] = iħq Σₖ εᵢⱼₖ Bₖ` (stated for the cyclic pairs
`(k+1, k+2)`), then `(σ·π)² = π·π − ħq σ·B`. -/
theorem pauliDot_mul_self_of_comm (ħ q : ℝ) (π B : Fin 3 → A)
    (hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (Complex.I * ħ * q) • B k) :
    pauliDot π * pauliDot π = scalar (Fin 2) (opDot π π) - ((ħ : ℂ) * q) • pauliDot B := by
  have hc : opCross π π = (Complex.I * ħ * q) • B := by
    ext k; fin_cases k
    · simpa [opCross] using hComm 0
    · simpa [opCross] using hComm 1
    · simpa [opCross] using hComm 2
  have hI : Complex.I * (Complex.I * ħ * q) = -((ħ : ℂ) * q) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [pauliDot_mul_pauliDot, hc, pauliDot_smul, smul_smul, hI, neg_smul, sub_eq_add_neg]

/-- With `g = 2` the Zeeman term is `−(qħ/(2m)) σ·B`. -/
theorem pauliZeeman_two (q m ħ : ℝ) (B : Fin 3 → A) :
    pauliZeeman 2 q m ħ B = -((q : ℂ) * ħ / (2 * m)) • pauliDot B := by
  rw [pauliZeeman, pauliSpinDot, smul_smul]
  congr 1; push_cast; ring

/-- **Pauli Hamiltonian.** Under the commutation relations,
`H_P = π²/(2m) + qφ − μ·B` with `μ = g (q/(2m)) S`, `S = ħσ/2` and `g = 2`. -/
theorem pauliHamiltonian_eq (m ħ q : ℝ) (π B : Fin 3 → A) (φ : A) (hm : m ≠ 0)
    (hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (Complex.I * ħ * q) • B k) :
    pauliHamiltonian m q π φ
      = scalar (Fin 2) ((2 * (m : ℂ))⁻¹ • opDot π π + (q : ℂ) • φ) + pauliZeeman 2 q m ħ B := by
  rw [pauliHamiltonian, pauliDot_mul_self_of_comm ħ q π B hComm, pauliZeeman_two, map_add,
    smul_sub, smul_smul]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have : scalar (Fin 2) ((2 * (m : ℂ))⁻¹ • opDot π π)
      = (2 * (m : ℂ))⁻¹ • scalar (Fin 2) (opDot π π) := by
    ext i j; simp [Matrix.smul_apply, Matrix.diagonal_apply]
  rw [this]
  have hcoef : (2 * (m : ℂ))⁻¹ * (ħ * q) = (q : ℂ) * ħ / (2 * m) := by field_simp
  rw [hcoef, neg_smul]; abel

/-- **`g = 2` exactly.** For `m, ħ, q ≠ 0` and `B ≠ 0`, the Pauli Hamiltonian has the form
`π²/(2m) + qφ − g (q/(2m)) S·B` only for `g = 2`. -/
theorem pauliHamiltonian_eq_zeeman_iff (m ħ q g : ℝ) (π B : Fin 3 → A) (φ : A) (hm : m ≠ 0)
    (hħ : ħ ≠ 0) (hq : q ≠ 0) (hB : B ≠ 0)
    (hComm : ∀ k : Fin 3, π (k + 1) * π (k + 2) - π (k + 2) * π (k + 1)
      = (Complex.I * ħ * q) • B k) :
    pauliHamiltonian m q π φ
      = scalar (Fin 2) ((2 * (m : ℂ))⁻¹ • opDot π π + (q : ℂ) • φ) + pauliZeeman g q m ħ B
      ↔ g = 2 := by
  rw [pauliHamiltonian_eq m ħ q π B φ hm hComm, add_right_inj]
  constructor
  · intro h
    rw [pauliZeeman, pauliZeeman, pauliSpinDot, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, pauliDot_eq_zero_iff] at h
    rcases h with h | h
    · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
      push_cast at h
      have h2 : ((g : ℂ) - 2) * (q * ħ / (4 * m)) = 0 := by
        linear_combination h
      rcases mul_eq_zero.1 h2 with h2 | h2
      · have : ((g : ℝ) : ℂ) = 2 := by linear_combination h2
        exact_mod_cast this
      · exfalso; field_simp at h2; simp_all
    · exact absurd h hB
  · rintro rfl; rfl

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
  rw [diracPauliBlock, fromBlocks_mulVec] at hEig
  have hU := congrArg (fun v => v ∘ Sum.inl) hEig
  have hL := congrArg (fun v => v ∘ Sum.inr) hEig
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hU hL
  replace hU : _ = ((m : ℂ) * c ^ 2 + ε) • ψ := hU
  replace hL : _ = ((m : ℂ) * c ^ 2 + ε) • χ := hL
  set E : ℂ := (m : ℂ) * c ^ 2 + ε
  have hXmat : scalar (Fin 2) (((ε : ℂ) + 2 * (m * c ^ 2)) • 1 - (q : ℂ) • φ)
      = E • (1 : Matrix (Fin 2) (Fin 2) A)
        - scalar (Fin 2) (-((m : ℂ) * c ^ 2) • 1 + (q : ℂ) • φ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [E]; module
    · simp [hij, Matrix.one_apply_ne hij]
  have hYmat : scalar (Fin 2) ((ε : ℂ) • 1 - (q : ℂ) • φ)
      = E • (1 : Matrix (Fin 2) (Fin 2) A)
        - scalar (Fin 2) (((m : ℂ) * c ^ 2) • 1 + (q : ℂ) • φ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [E]; module
    · simp [hij, Matrix.one_apply_ne hij]
  have hX : scalar (Fin 2) (((ε : ℂ) + 2 * (m * c ^ 2)) • 1 - (q : ℂ) • φ) *ᵥ χ
      = ((c : ℂ) • pauliDot π) *ᵥ ψ := by
    rw [hXmat, sub_mulVec, smul_mulVec, one_mulVec, ← hL]; abel
  have hχ : χ = R *ᵥ (((c : ℂ) • pauliDot π) *ᵥ ψ) := by
    rw [← hX, mulVec_mulVec, hInv, one_mulVec]
  have hM : (c : ℂ) • pauliDot π * R * ((c : ℂ) • pauliDot π)
      = ((c : ℂ) ^ 2) • (pauliDot π * R * pauliDot π) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  refine ⟨?_, ?_⟩
  · rw [hχ, mulVec_mulVec, mul_smul_comm, smul_mulVec]
  · rw [hYmat, sub_mulVec, smul_mulVec, one_mulVec, ← hU, add_sub_cancel_left, hχ,
      mulVec_mulVec, mulVec_mulVec, hM, smul_mulVec]

end Coelestis.Relativistic
