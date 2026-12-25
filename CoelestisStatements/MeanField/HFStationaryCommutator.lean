import QM.ManyBody.HartreeFockAufbau
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed

/-!
# MF-17 · Rotational first variations and the Fock commutator

The trace of Fᵀ against the infinitesimal unitary variation [K,P] is
the linear Hartree–Fock variation at the density projection P. All
real trace variations vanish iff the Fock matrix commutes with Pᵀ.
The reverse argument tests a skew-adjoint generator proportional to
the commutator itself, reducing stationarity to its squared trace norm.
-/
namespace Coelestis.MeanField

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- For Hermitian density and Fock operators, infinitesimal orbital stationarity
is equivalent to the projector commutator equation. -/
theorem hf_rotational_stationarity_iff {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ}
    (hP : P.IsHermitian) (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) :
    let F := fockMat h V P
    (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
      (trace (Fᵀ * (K * P - P * K))).re = 0) ↔ F * Pᵀ = Pᵀ * F := by
  sorry

end Coelestis.MeanField

/-!
## MF-17 / MF-02 · Hartree–Fock stationarity as a vanishing energy derivative along unitary rotations

**Theory.** A density matrix `P` is a stationary point of the Hartree–Fock functional on the
manifold of unitarily rotated densities iff the Fock matrix commutes with it. MF-17
(`hf_rotational_stationarity_iff`) states this with the trace pairing `Re Tr(Fᵀ [K, P])` taken as
the definition of the first variation. Here that pairing is derived: it is the derivative at
`t = 0` of the actual energy `hfEnergy h V` (lean_dft) along the curve
`P(t) = exp(tK) P exp(−tK)`.

**Setting.** `M` spin orbitals, one-body matrix `h`, pair-space interaction `V` (both Hermitian),
Hermitian density `P`. Generators `K` are skew-adjoint (`Kᴴ = −K`), so `exp(tK)` is unitary;
unitarity is not needed for the derivative. The curve is written
`unitaryRotatedDensity K P t = exp(t • K) * P * exp(t • (−K))` with Mathlib's `NormedSpace.exp`.
Conventions for `hfEnergy` and `fockMat` are those of lean_dft (`γ_ij = ⟨c_i† c_j⟩`).

**Results.**
1. `hfEnergy_hasDerivAt_of_entries`: along any curve of matrices whose entries are differentiable
   at `t₀` with velocity `X`, the derivative of `hfEnergy` is `Re Σ_ab F(D(t₀))_ab X_ab`.
2. `unitaryRotatedDensity_hasDerivAt_entry`: the entries of `exp(tK) P exp(−tK)` have derivative
   `[K, P]` at `t = 0`.
3. `hfEnergy_unitaryRotatedDensity_hasDerivAt`: the energy along the rotation has derivative
   `Re Tr(F(P)ᵀ [K, P])` at `0`.
4. `hf_rotation_stationary_iff`: for Hermitian `h`, `V`, `P`, the energy derivative along every
   skew-adjoint rotation vanishes at `0` iff `F(P) Pᵀ = Pᵀ F(P)`.

**Assumptions.** Hermiticity of `h`, `V`, `P` (explicit hypotheses). No idempotency is used: the
statement holds on all Hermitian densities, in particular on projectors.

**Proof sketch.** `hfEnergy` is a real part of a polynomial in the entries; the product and sum
rules give the derivative `Σ h X + pairForm(D, X) + pairForm(X, D)`, which lean_dft's
`linear_eq_fockMat` rewrites to `Σ F X`. The derivative of `exp(tK)` at `0` is `K` (Mathlib
`hasDerivAt_exp_smul_const`, under the `L∞` operator norm as a local instance), so the product rule
gives `K P − P K`. Uniqueness of derivatives and MF-17 give the equivalence.

**Not covered.** Second variations, minimality, the continuum theory, and the restriction to
rank-`N` projectors (the rotation preserves it but this is not used).

Catalogue: MF-17 (derivation of the assumed first variation); also the HasDerivAt form asked for
in MF-02. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix QM.ManyBody

variable {M : ℕ}

/-- The density rotated by the one-parameter group `exp(tK)`: `exp(tK) P exp(−tK)`. -/
noncomputable def unitaryRotatedDensity (K P : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  NormedSpace.exp (t • K) * P * NormedSpace.exp (t • (-K))

/-- The entrywise pairing `Σ_ab F_ab X_ab` is `Tr(Fᵀ X)`. -/
theorem sum_mul_eq_trace_transpose_mul (F X : Matrix (Fin M) (Fin M) ℂ) :
    ∑ a, ∑ b, F a b * X a b = trace (Fᵀ * X) := by
  sorry

/-- The rotation starts at `P`. -/
theorem unitaryRotatedDensity_zero (K P : Matrix (Fin M) (Fin M) ℂ) :
    unitaryRotatedDensity K P 0 = P := by
  sorry

/-- Chain rule for the Hartree–Fock functional along an entrywise differentiable curve. -/
theorem hfEnergy_hasDerivAt_of_entries (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    {D : ℝ → Matrix (Fin M) (Fin M) ℂ} {X : Matrix (Fin M) (Fin M) ℂ} {t₀ : ℝ}
    (hD : ∀ i j, HasDerivAt (fun t => D t i j) (X i j) t₀) :
    HasDerivAt (fun t => hfEnergy h V (D t))
      (∑ a, ∑ b, fockMat h V (D t₀) a b * X a b).re t₀ := by
  sorry

/-- The entries of `exp(tK) P exp(−tK)` have derivative `[K, P]` at `t = 0`. -/
theorem unitaryRotatedDensity_hasDerivAt_entry (K P : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
    HasDerivAt (fun t : ℝ => unitaryRotatedDensity K P t i j) ((K * P - P * K) i j) 0 := by
  sorry

/-- **First variation along a unitary rotation.** The Hartree–Fock energy of
`exp(tK) P exp(−tK)` has derivative `Re Tr(F(P)ᵀ [K, P])` at `t = 0`. -/
theorem hfEnergy_unitaryRotatedDensity_hasDerivAt (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (K P : Matrix (Fin M) (Fin M) ℂ) :
    HasDerivAt (fun t : ℝ => hfEnergy h V (unitaryRotatedDensity K P t))
      (trace ((fockMat h V P)ᵀ * (K * P - P * K))).re 0 := by
  sorry

/-- **Hartree–Fock equations from the energy.** For Hermitian `h`, `V` and density `P`, the
derivative at `0` of the Hartree–Fock energy along `exp(tK) P exp(−tK)` vanishes for every
skew-adjoint `K` iff the Fock matrix commutes with `Pᵀ`. -/
theorem hf_rotation_stationary_iff {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.IsHermitian)
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) :
    (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
      HasDerivAt (fun t : ℝ => hfEnergy h V (unitaryRotatedDensity K P t)) 0 0) ↔
      fockMat h V P * Pᵀ = Pᵀ * fockMat h V P := by
  sorry

end Coelestis.MeanField
