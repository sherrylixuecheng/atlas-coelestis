import CoelestisStatements.MeanField.Stability
import Mathlib.Tactic.Module

/-!
# Hartree–Fock stability matrices from the energy of a rotated determinant (MF-07 extension)

**Theory.** MF-07 takes the stability blocks `A`, `B` as given real matrices. Here they are derived.
The Hartree–Fock energy of a real orbital rotation of the reference determinant is expanded to
second order in the rotation parameters `κ_{ia}`. The first-order term vanishes and the
second-order term is MF-07's `secondOrderEnergy A B κ κ = ½ [κ; κ]ᵀ [[A, B], [B, A]] [κ; κ]
= κᵀ (A + B) κ`, with
`A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`.

**Setting.** A finite real spin-orbital basis `o ⊕ v`: `o` occupied, `v` virtual orbitals of the
reference determinant, whose density matrix is `D₀ = refDensity = [[1, 0], [0, 0]]`. Rotation
parameters `κ : o × v → ℝ`, one per occupied–virtual pair (MF-07's index type is `ι = o × v`).
The generator is the real antisymmetric `K` with `K_{ai} = κ_{ia}`, `K_{ia} = −κ_{ia}` and zero
`oo` and `vv` blocks. The rotated orbital coefficients are `U(t) = 1 + tK + (t²/2)K²`, the
second-order truncation of `exp(tK)`, and the rotated density is `D(t) = U(t) D₀ U(t)ᵀ`.
The energy of a density matrix is the Hartree–Fock functional
`E(D) = Σ_pq h_pq D_pq + ½ Σ_pqrs ⟨pq‖rs⟩ D_pr D_qs`. For an idempotent density
`D_pr = Σ_i C_pi C_ri` this is `Σ_i h_ii + ½ Σ_ij ⟨ij‖ij⟩` in the occupied orbitals.
The Fock matrix of the reference is `F_pr = h_pr + Σ_qs ⟨pq‖rs⟩ (D₀)_qs`.

**Assumptions** (explicit hypotheses).
* `IsRealAntisymERI g`: `g p q r s = ⟨pq‖rs⟩` is antisymmetric in its first pair,
  `⟨qp‖rs⟩ = −⟨pq‖rs⟩`, and real-symmetric under exchange of bra and ket, `⟨rs‖pq⟩ = ⟨pq‖rs⟩`
  (real orbitals). The pair exchange `⟨qp‖sr⟩ = ⟨pq‖rs⟩` follows (`IsRealAntisymERI.swap`).
* `hCanon`: canonical reference, `F_pq = ε_p δ_pq`. This contains both the Brillouin condition
  `F_ai = 0` and diagonal occupied and virtual blocks.

**Version.** Spin-orbital (unrestricted, general) basis, real orbitals, real rotations only.
The statement is the second-order Taylor expansion along each ray `t ↦ tκ`:
`E(D(t)) = E(D₀) + t² · secondOrderEnergy A B κ κ + t³ r(t)` with `r` continuous. Continuity of
`r` makes the `t²` coefficient unique, and the absence of a `t` term is the stationarity of the
canonical reference.

**Proof sketch.**
1. `Kᵀ = −K`, so `U(t)ᵀ = 1 − tK + (t²/2)K²`. Expanding,
   `D(t) = D₀ + t D₁ + t² D₂ + t³ D₃ + t⁴ D₄` with `D₁ = [K, D₀]`,
   `D₂ = ½(K²D₀ + D₀K²) − K D₀ K`. In blocks, `D₁ = [[0, κ], [κᵀ, 0]]` and
   `D₂ = [[−κκᵀ, 0], [0, κᵀκ]]`.
2. `E` is quadratic in `D`. With the pair-exchange symmetry,
   `E(D₀ + X) = E(D₀) + Σ F X + ½ Σ ⟨pq‖rs⟩ X_pr X_qs` exactly.
3. The `t` coefficient is `Σ F D₁ = 0`, since `F` is diagonal and `D₁` has zero diagonal. The `t²`
   coefficient is `Σ F D₂ + ½ Σ ⟨pq‖rs⟩ (D₁)_pr (D₁)_qs`. The first term is
   `Σ_ia (ε_a − ε_i) κ_ia²`. The second has four nonzero block terms. Bra–ket symmetry pairs them,
   giving `Σ κ_ia κ_jb (⟨aj‖ib⟩ + ⟨ab‖ij⟩)`. The higher powers form the continuous remainder.

**Not covered.** The exact exponential `exp(tK)`: `U(t)` agrees with it up to `O(t³)`, so the
`t²` coefficients coincide, but this agreement is not formalized. Also not covered: complex
rotations, and with them the identification of the full matrix `[[A, B], [B, A]]` and of `A − B`;
restricted and spin-adapted (singlet and triplet) blocks; non-canonical orbitals; the equality of
the density functional `E(D)` with the many-electron expectation `⟨Φ|H|Φ⟩` (Slater–Condon rules);
and any local-minimum statement about the exact determinant manifold.

Catalogue id: MF-07 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix

/-- Symmetries of real antisymmetrized two-electron integrals `g p q r s = ⟨pq‖rs⟩`. -/
structure IsRealAntisymERI {n : Type*} (g : n → n → n → n → ℝ) : Prop where
  /-- Antisymmetry in the first pair: `⟨qp‖rs⟩ = −⟨pq‖rs⟩`. -/
  antisymm : ∀ p q r s, g q p r s = -g p q r s
  /-- Real orbitals: exchanging bra and ket leaves the integral unchanged, `⟨rs‖pq⟩ = ⟨pq‖rs⟩`. -/
  herm : ∀ p q r s, g r s p q = g p q r s

/-- Pair exchange `⟨qp‖sr⟩ = ⟨pq‖rs⟩`, a consequence of antisymmetry and bra–ket symmetry. -/
theorem IsRealAntisymERI.swap {n : Type*} {g : n → n → n → n → ℝ} (hERI : IsRealAntisymERI g)
    (p q r s : n) : g q p s r = g p q r s := by
  sorry

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Density matrix `D₀` of the reference determinant: identity on the occupied block. -/
def refDensity : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  fromBlocks 1 0 0 0

/-- The real antisymmetric rotation generator `K`, with `K_{ai} = κ_{ia}` and `K_{ia} = −κ_{ia}`. -/
def rotationGenerator (κ : o × v → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  fromBlocks 0 (-(Matrix.of fun i a => κ (i, a))) (Matrix.of fun i a => κ (i, a))ᵀ 0

/-- Second-order truncation `U(t) = 1 + tK + (t²/2) K²` of the orbital rotation `exp(tK)`. -/
noncomputable def rotationTruncation (κ : o × v → ℝ) (t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  1 + t • rotationGenerator κ + (t ^ 2 / 2) • (rotationGenerator κ * rotationGenerator κ)

/-- Density matrix `U(t) D₀ U(t)ᵀ` of the rotated orbitals. -/
noncomputable def rotatedDensity (κ : o × v → ℝ) (t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  rotationTruncation κ t * refDensity * (rotationTruncation κ t)ᵀ

/-- Hartree–Fock energy of a density matrix,
`E(D) = Σ_pq h_pq D_pq + ½ Σ_pqrs ⟨pq‖rs⟩ D_pr D_qs`. -/
noncomputable def hfEnergy (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D : Matrix (o ⊕ v) (o ⊕ v) ℝ) : ℝ :=
  (∑ p, ∑ q, h p q * D p q) + (1 / 2) * ∑ p, ∑ q, ∑ r, ∑ s, g p q r s * D p r * D q s

/-- Fock matrix of the reference determinant, `F_pr = h_pr + Σ_qs ⟨pq‖rs⟩ (D₀)_qs`. -/
def fockMatrix (h : Matrix (o ⊕ v) (o ⊕ v) ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  h + Matrix.of fun p r => ∑ q, ∑ s, g p q r s * refDensity q s

/-- `A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩`. -/
def hessianA (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (o × v) (o × v) ℝ :=
  diagonal (fun x : o × v => ε (Sum.inr x.2) - ε (Sum.inl x.1)) +
    Matrix.of fun x y : o × v => g (Sum.inr x.2) (Sum.inl y.1) (Sum.inl x.1) (Sum.inr y.2)

/-- `B_{ia,jb} = ⟨ab‖ij⟩`. -/
def hessianB (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) : Matrix (o × v) (o × v) ℝ :=
  Matrix.of fun x y : o × v => g (Sum.inr x.2) (Sum.inr y.2) (Sum.inl x.1) (Sum.inl y.1)

/-- `B` is symmetric, so it meets MF-07's hypothesis on `B`. -/
theorem hessianB_isHermitian {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealAntisymERI g) : (hessianB g).IsHermitian := by
  sorry

/-- `A` is symmetric, so it meets MF-07's hypothesis on `A`. -/
theorem hessianA_isHermitian (ε : o ⊕ v → ℝ) {g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealAntisymERI g) : (hessianA ε g).IsHermitian := by
  sorry

/-! ### Main result -/

/-- **Hartree–Fock stability matrices from the energy (MF-07 extension).** For a canonical
reference determinant and real antisymmetrized integrals, the energy of the determinant rotated by
`U(t) = 1 + tK + (t²/2)K²`, with `K = rotationGenerator κ`, is
`E₀ + t² · secondOrderEnergy A B κ κ + O(t³)`. Here
`A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`, and the remainder is `t³`
times a continuous function. In MF-07's convention, `½ [κ; κ]ᵀ [[A, B], [B, A]] [κ; κ] = κᵀ(A + B)κ`
is the second-order energy of the real rotation `κ`. -/
theorem hfEnergy_rotation_expansion (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (hERI : IsRealAntisymERI g)
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ t : ℝ,
      hfEnergy h g (rotatedDensity κ t) =
        hfEnergy h g refDensity + t ^ 2 * secondOrderEnergy (hessianA ε g) (hessianB g) κ κ +
          t ^ 3 * r t := by
  sorry

end Coelestis.MeanField
