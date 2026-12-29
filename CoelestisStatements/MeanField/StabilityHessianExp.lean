import CoelestisStatements.MeanField.StabilityHessian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# MF-20 · Hartree–Fock stability matrices along the exact rotation `exp(tK)` (statement)

**Theory.** `StabilityHessian` (MF-20.4) expands the Hartree–Fock energy of the reference determinant
rotated by the second-order truncation `U(t) = 1 + tK + (t²/2)K²` of the orbital rotation. The
physical rotation is the exact exponential `exp(tK)` (an orthogonal matrix, since `Kᵀ = −K`). This
file shows that the exponential and the truncation agree to `O(t³)` entrywise, and hence that the
energy along the exact rotation has the same expansion:
`E(exp(tK) D₀ exp(tK)ᵀ) = E₀ + t² · secondOrderEnergy A B κ κ + O(t³)`, with MF-07/MF-20's stability
blocks `A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`. So the first-order
term vanishes and the Hessian of the energy along every real rotation ray is `A + B`.

**Setting.** As in `StabilityHessian`: finite real spin-orbital basis `o ⊕ v`, reference density
`D₀ = refDensity`, rotation parameters `κ : o × v → ℝ`, generator `K = rotationGenerator κ`, and the
Hartree–Fock functional `hfEnergy h g`. The exponential is Mathlib's `NormedSpace.exp` on matrices.
`O(t³)` is `Asymptotics.IsBigO` at `t → 0`.

**Assumptions** (explicit hypotheses, the same as MF-20.4): `IsRealAntisymERI g` (antisymmetrized
real integrals) and `hCanon` (canonical reference, `F_pq = ε_p δ_pq`). The entrywise agreement of
`exp(tK)` with `U(t)` needs no hypothesis.

**Proof sketch.**
1. `exp` has the power series `expSeries` at `0` with infinite radius; Mathlib's Taylor bound
   `HasFPowerSeriesAt.isBigO_sub_partialSum_pow` with three terms gives
   `exp(y) − (1 + y + y²/2) = O(‖y‖³)` (any matrix norm; the `L∞` operator norm is used). Along
   `y = tK` this is `O(t³)`, and every entry is bounded by the operator norm.
2. `exp(tK) D₀ exp(tK)ᵀ − U D₀ Uᵀ = Δ D₀ exp(tK)ᵀ + U D₀ Δᵀ` with `Δ = exp(tK) − U`; entries of `U` and
   `exp(tK)` are bounded near `t = 0`, so the densities differ by `O(t³)` entrywise.
3. `E` is quadratic in `D`, so the energies differ by `O(t³)`; combine with MF-20.4, whose remainder
   `t³ r(t)` (with `r` continuous) is also `O(t³)`.

**Not covered.** Complex rotations, and with them the full matrix `[[A, B], [B*, A*]]` and `A − B`;
restricted and spin-adapted blocks; non-canonical orbitals; the Slater–Condon identification of
`E(D)` with `⟨Φ|H|Φ⟩`; local-minimum statements on the determinant manifold.

Catalogue id: MF-20 (proposed MF-20.5, MF-20.6). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix Asymptotics Filter Topology

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Density matrix `exp(tK) D₀ exp(tK)ᵀ` of the orbitals rotated by the exact exponential of
`K = rotationGenerator κ`. -/
noncomputable def expRotatedDensity (κ : o × v → ℝ) (t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  NormedSpace.exp (t • rotationGenerator κ) * refDensity *
    (NormedSpace.exp (t • rotationGenerator κ))ᵀ

/-- **The truncated rotation agrees with `exp(tK)` to third order.** Every entry of
`exp(tK) − (1 + tK + (t²/2)K²)` is `O(t³)` as `t → 0`. -/
theorem expRotation_sub_truncation_isBigO (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => (NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t) p q)
      =O[𝓝 0] fun t => t ^ 3 := by
  sorry

/-- **Hartree–Fock stability matrices along the exact rotation.** For a canonical reference
determinant and real antisymmetrized integrals, the energy of the determinant rotated by the exact
orbital rotation `exp(tK)` is `E₀ + t² · secondOrderEnergy A B κ κ + O(t³)`, with
`A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`. -/
theorem hfEnergy_expRotation_expansion (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (hERI : IsRealAntisymERI g)
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    (fun t : ℝ => hfEnergy h g (expRotatedDensity κ t) - hfEnergy h g refDensity -
        t ^ 2 * secondOrderEnergy (hessianA ε g) (hessianB g) κ κ)
      =O[𝓝 0] fun t => t ^ 3 := by
  sorry

end Coelestis.MeanField
