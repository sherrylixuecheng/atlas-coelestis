import ChemPaperLib.MaterialsAndSolidState.BandTheory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Hückel spectrum of an alternating heteroatom ring (CG-02)

Setting. A ring of `2n` sites labelled by `ZMod (2n)`, with `n ≥ 1`. Sites of even label carry the
Coulomb integral `α_A`, sites of odd label `α_B` (the pattern ABAB…, consistent around the ring
because `2n` is even). Nearest neighbours `x` and `x ± 1` are coupled by the resonance integral
`β`. The Hückel matrix `heteroRingHuckel n α_A α_B β` is written over `ℂ` with real entries as
the sum of the on-site diagonal and the two shifts; for `n ≥ 2` this is exactly the ring's Hückel
matrix, and for `n = 1` the two shifts coincide, so the off-diagonal entry is `2β` (the two-site
ring counted with both bonds).

Results.
* `heteroRingHuckel_mulVec`: the action
  `(H ψ)(x) = α(x) ψ(x) + β ψ(x+1) + β ψ(x−1)`.
* `heteroRingHuckel_bloch_eigen`: for every `ω` with `ω^(2n) = 1` and amplitudes `(u, v)` solving
  the 2×2 Bloch problem `[[α_A, β(ω + ω⁻¹)], [β(ω + ω⁻¹), α_B]] (u, v) = E (u, v)`, the Bloch
  vector `ψ(x) = (u or v by parity of x) · ω^x` satisfies `H ψ = E ψ`.
* `heteroRingHuckel_spectrum`: for every natural number `j` (in particular `j = 0, …, n−1`)
  both values `E = (α_A+α_B)/2 ± √(((α_A−α_B)/2)² + 4β² cos²(πj/n))` are eigenvalues, with an
  explicit nonzero Bloch eigenvector (`ω = exp(iπj/n)`, so `ω + ω⁻¹ = 2 cos(πj/n)`).

The parameters are arbitrary reals; `β ≠ 0` is not needed for these statements.

Proof sketch. The matrix-vector product collapses to three terms by `Σ_y [y = z] f(y) = f(z)`.
Shifting `x ↦ x + 1` flips the parity and multiplies `ω^x` by `ω` because `ω^(2n) = 1`. The 2×2
problem has a nonzero solution for the two roots of `(E − α_A)(E − α_B) = t²`, `t = 2β cos(πj/n)`.

Not covered: that these `2n` values exhaust the spectrum with the right multiplicities (an
eigenbasis), electron filling and total π energy, non-alternating heteroatom patterns, and
heteroatom-dependent resonance integrals.

Catalogue id: extension of CG-02. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Matrix

/-- A ring of `2n` sites with `n ≠ 0` has a nonzero number of sites. -/
instance heteroRingNeZero (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨by have hn := NeZero.ne n; omega⟩

/-- On-site Coulomb integral: `α_A` on even sites, `α_B` on odd sites. -/
def heteroSublatticeEnergy (n : ℕ) (αA αB : ℝ) (x : ZMod (2 * n)) : ℝ :=
  if x.val % 2 = 0 then αA else αB

/-- Hückel matrix of the alternating ring: on-site energies plus `β` on both ring shifts. -/
noncomputable def heteroRingHuckel (n : ℕ) (αA αB β : ℝ) :
    Matrix (ZMod (2 * n)) (ZMod (2 * n)) ℂ :=
  Matrix.of fun x y =>
    (if y = x then ((heteroSublatticeEnergy n αA αB x : ℝ) : ℂ) else 0) +
      (if y = x + 1 then (β : ℂ) else 0) + (if y = x - 1 then (β : ℂ) else 0)

/-- Bloch vector with sublattice amplitudes `u` (even sites) and `v` (odd sites), phase `ω^x`. -/
noncomputable def heteroRingBloch (n : ℕ) (u v ω : ℂ) (x : ZMod (2 * n)) : ℂ :=
  (if x.val % 2 = 0 then u else v) * ω ^ x.val

/-- The Hückel action on the alternating ring. -/
theorem heteroRingHuckel_mulVec (n : ℕ) [NeZero n] (αA αB β : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (x : ZMod (2 * n)) :
    (heteroRingHuckel n αA αB β *ᵥ ψ) x =
      ((heteroSublatticeEnergy n αA αB x : ℝ) : ℂ) * ψ x + (β : ℂ) * ψ (x + 1) +
        (β : ℂ) * ψ (x - 1) := by
  sorry

/-- Bloch vectors built from a solution of the 2×2 Bloch problem are eigenvectors of the ring. -/
theorem heteroRingHuckel_bloch_eigen (n : ℕ) [NeZero n] (αA αB β : ℝ) (u v ω E : ℂ)
    (hRoot : ω ^ (2 * n) = 1)
    (hA : (αA : ℂ) * u + (β : ℂ) * (ω + ω⁻¹) * v = E * u)
    (hB : (β : ℂ) * (ω + ω⁻¹) * u + (αB : ℂ) * v = E * v) :
    heteroRingHuckel n αA αB β *ᵥ heteroRingBloch n u v ω = E • heteroRingBloch n u v ω := by
  sorry

/-- Every level `(α_A+α_B)/2 ± √(((α_A−α_B)/2)² + 4β² cos²(πj/n))` of the alternating ring is an
eigenvalue of its Hückel matrix, with a nonzero Bloch eigenvector. -/
theorem heteroRingHuckel_spectrum (n : ℕ) [NeZero n] (αA αB β : ℝ) (j : ℕ) (E : ℝ)
    (hLevel : E = (αA + αB) / 2 +
        Real.sqrt (((αA - αB) / 2) ^ 2 + 4 * β ^ 2 * Real.cos (Real.pi * j / n) ^ 2) ∨
      E = (αA + αB) / 2 -
        Real.sqrt (((αA - αB) / 2) ^ 2 + 4 * β ^ 2 * Real.cos (Real.pi * j / n) ^ 2)) :
    ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ heteroRingHuckel n αA αB β *ᵥ ψ = (E : ℂ) • ψ := by
  sorry

/-! ## Bond-alternating (SSH) ring

The same `2n`-site ring with zero on-site energy and alternating resonance (hopping) integrals:
the bond `(x, x + 1)` carries `t1` when `x` is even (inside a two-site cell) and `t2` when `x` is
odd (between cells). This is the Su–Schrieffer–Heeger ring of `n` cells of length `a`. For
`n = 1` the two bonds join the same pair and add, so the off-diagonal entry is `t1 + t2`. -/

/-- Hopping on the bond `(x, x + 1)`: `t1` for even `x`, `t2` for odd `x`. -/
def sshBondHopping (n : ℕ) (t1 t2 : ℝ) (x : ZMod (2 * n)) : ℝ :=
  if x.val % 2 = 0 then t1 else t2

/-- Hamiltonian of the SSH ring of `n` cells: `H x (x+1) = H (x+1) x = sshBondHopping x`. -/
noncomputable def sshRing (n : ℕ) (t1 t2 : ℝ) : Matrix (ZMod (2 * n)) (ZMod (2 * n)) ℂ :=
  Matrix.of fun x y =>
    (if y = x + 1 then ((sshBondHopping n t1 t2 x : ℝ) : ℂ) else 0) +
      (if y = x - 1 then ((sshBondHopping n t1 t2 (x - 1) : ℝ) : ℂ) else 0)

/-- The action of the SSH ring: `(H ψ)(x) = t(x) ψ(x+1) + t(x−1) ψ(x−1)`. -/
theorem sshRing_mulVec (n : ℕ) [NeZero n] (t1 t2 : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (x : ZMod (2 * n)) :
    (sshRing n t1 t2 *ᵥ ψ) x =
      ((sshBondHopping n t1 t2 x : ℝ) : ℂ) * ψ (x + 1) +
        ((sshBondHopping n t1 t2 (x - 1) : ℝ) : ℂ) * ψ (x - 1) := by
  sorry

/-- Bloch vectors whose sublattice amplitudes solve the off-diagonal 2×2 Bloch problem
`[[0, t1 ω + t2 ω⁻¹], [t1 ω⁻¹ + t2 ω, 0]] (u, v) = E (u, v)` are eigenvectors of the SSH ring. -/
theorem sshRing_bloch_eigen (n : ℕ) [NeZero n] (t1 t2 : ℝ) (u v ω E : ℂ)
    (hRoot : ω ^ (2 * n) = 1)
    (hA : ((t1 : ℂ) * ω + (t2 : ℂ) * ω⁻¹) * v = E * u)
    (hB : ((t1 : ℂ) * ω⁻¹ + (t2 : ℂ) * ω) * u = E * v) :
    sshRing n t1 t2 *ᵥ heteroRingBloch n u v ω = E • heteroRingBloch n u v ω := by
  sorry

/-- SSH dispersion from the Hamiltonian: at every allowed wave vector `k = 2πj/(n a)` of the
ring with cell length `a ≠ 0`, both `±√(t1² + t2² + 2 t1 t2 cos(k a))` (FormalChem's
`sshBranchSq`) are eigenvalues of the SSH ring with a nonzero eigenvector. -/
theorem sshRing_spectrum (n : ℕ) [NeZero n] (t1 t2 a : ℝ) (hLattice : a ≠ 0) (j : ℕ) (E : ℝ)
    (hLevel : E = Real.sqrt (ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq t1 t2 a
        (2 * Real.pi * j / (n * a))) ∨
      E = -Real.sqrt (ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq t1 t2 a
        (2 * Real.pi * j / (n * a)))) :
    ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ := by
  sorry

/-- No level of the SSH ring lies inside the gap: every eigenvalue satisfies
`||t1| − |t2|| ≤ |E|`, for all real hoppings and every ring size. -/
theorem sshRing_gap (n : ℕ) [NeZero n] (t1 t2 E : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (hNonzero : ψ ≠ 0) (hEigen : sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ) :
    |(|t1| - |t2|)| ≤ |E| := by
  sorry

/-- For an even number of cells both `±|t1 − t2|` are levels of the SSH ring (wave vector
`k = π/a`). With `t1 t2 ≥ 0` this attains the bound of `sshRing_gap`, so the one-particle gap
of the ring is `2|t1 − t2|`. -/
theorem sshRing_gap_attained (n : ℕ) [NeZero n] (hEven : Even n) (t1 t2 : ℝ) :
    (∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((|t1 - t2| : ℝ) : ℂ) • ψ) ∧
      ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((-|t1 - t2| : ℝ) : ℂ) • ψ := by
  sorry

end Coelestis.ChemicalGraph

