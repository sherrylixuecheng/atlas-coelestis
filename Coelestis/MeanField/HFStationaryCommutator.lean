import QM.ManyBody.HartreeFockAufbau
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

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
  dsimp only
  let F := fockMat h V P
  let A := Fᵀ
  let C := P * A - A * P
  have hA : A.IsHermitian := (fockMat_isHermitian h V hh hV hP).transpose
  have hK : Cᴴ = -C := by
    dsimp [C]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hP.eq]
    abel
  have hTrace (K : Matrix (Fin M) (Fin M) ℂ) :
      trace (A * (K * P - P * K)) = trace (C * K) := by
    dsimp [C]
    rw [mul_sub, sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc A K P, trace_mul_cycle]
    congr 2 <;> simp [Matrix.mul_assoc]
  change (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
    (trace (A * (K * P - P * K))).re = 0) ↔ F * Pᵀ = Pᵀ * F
  constructor
  · intro hStat
    have hc : (C * Cᴴ).trace.re = 0 := by
      rw [← hTrace]
      apply hStat
      rw [conjTranspose_conjTranspose, hK, neg_neg]
    have hHerm : (C * Cᴴ).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    have hReal : star (C * Cᴴ).trace = (C * Cᴴ).trace := by
      rw [← trace_conjTranspose, hHerm.eq]
    have hz : C = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by
      rw [← Complex.conj_eq_iff_re.mp hReal, hc, Complex.ofReal_zero])
    have hp : P * A = A * P := sub_eq_zero.mp hz
    simpa [A, transpose_mul] using congrArg Matrix.transpose hp
  · intro hEq K _
    have hp : P * A = A * P := by
      simpa [A, transpose_mul] using congrArg Matrix.transpose hEq
    have hc : C = 0 := sub_eq_zero.mpr hp
    rw [hTrace, hc, zero_mul, trace_zero, Complex.zero_re]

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
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The rotation starts at `P`. -/
theorem unitaryRotatedDensity_zero (K P : Matrix (Fin M) (Fin M) ℂ) :
    unitaryRotatedDensity K P 0 = P := by
  simp [unitaryRotatedDensity]

/-- Chain rule for the Hartree–Fock functional along an entrywise differentiable curve. -/
theorem hfEnergy_hasDerivAt_of_entries (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    {D : ℝ → Matrix (Fin M) (Fin M) ℂ} {X : Matrix (Fin M) (Fin M) ℂ} {t₀ : ℝ}
    (hD : ∀ i j, HasDerivAt (fun t => D t i j) (X i j) t₀) :
    HasDerivAt (fun t => hfEnergy h V (D t))
      (∑ a, ∑ b, fockMat h V (D t₀) a b * X a b).re t₀ := by
  have hlin : HasDerivAt (fun t => ∑ i, ∑ j, h i j * D t i j) (∑ i, ∑ j, h i j * X i j) t₀ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        (hD i j).const_mul (h i j)
  have hterm : ∀ i j k l : Fin M,
      HasDerivAt (fun t => V (i, j) (k, l) * (D t i k * D t j l - D t i l * D t j k))
        (V (i, j) (k, l) * ((X i k * D t₀ j l + D t₀ i k * X j l) -
          (X i l * D t₀ j k + D t₀ i l * X j k))) t₀ :=
    fun i j k l =>
      (((hD i k).fun_mul (hD j l)).fun_sub ((hD i l).fun_mul (hD j k))).const_mul _
  have hsum :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
          HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
            hterm i j k l
  have hval : (2⁻¹ : ℂ) * (∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) *
      ((X i k * D t₀ j l + D t₀ i k * X j l) - (X i l * D t₀ j k + D t₀ i l * X j k))) =
      pairForm V (D t₀) X + pairForm V X (D t₀) := by
    simp only [pairForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hquad : HasDerivAt (fun t => pairForm V (D t) (D t))
      (pairForm V (D t₀) X + pairForm V X (D t₀)) t₀ := by
    have h2 := hsum.const_mul (2⁻¹ : ℂ)
    rw [hval] at h2
    exact h2
  have hc := hlin.fun_add hquad
  rw [← add_assoc, linear_eq_fockMat h V (D t₀) X] at hc
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hc

/-- The entries of `exp(tK) P exp(−tK)` have derivative `[K, P]` at `t = 0`. -/
theorem unitaryRotatedDensity_hasDerivAt_entry (K P : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) :
    HasDerivAt (fun t : ℝ => unitaryRotatedDensity K P t i j) ((K * P - P * K) i j) 0 := by
  let _ : NormedRing (Matrix (Fin M) (Fin M) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix (Fin M) (Fin M) ℂ →L[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  have hR := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) K (0 : ℝ)).mul_const P).fun_mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) (0 : ℝ))
  refine (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hR).congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul]
  change (K * P + P * -K) i j = (K * P - P * K) i j
  rw [mul_neg, ← sub_eq_add_neg]

/-- **First variation along a unitary rotation.** The Hartree–Fock energy of
`exp(tK) P exp(−tK)` has derivative `Re Tr(F(P)ᵀ [K, P])` at `t = 0`. -/
theorem hfEnergy_unitaryRotatedDensity_hasDerivAt (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (K P : Matrix (Fin M) (Fin M) ℂ) :
    HasDerivAt (fun t : ℝ => hfEnergy h V (unitaryRotatedDensity K P t))
      (trace ((fockMat h V P)ᵀ * (K * P - P * K))).re 0 := by
  have hD := hfEnergy_hasDerivAt_of_entries h V (D := unitaryRotatedDensity K P)
    (X := K * P - P * K) (t₀ := 0)
    (fun i j => unitaryRotatedDensity_hasDerivAt_entry K P i j)
  rw [unitaryRotatedDensity_zero, sum_mul_eq_trace_transpose_mul] at hD
  exact hD

/-- **Hartree–Fock equations from the energy.** For Hermitian `h`, `V` and density `P`, the
derivative at `0` of the Hartree–Fock energy along `exp(tK) P exp(−tK)` vanishes for every
skew-adjoint `K` iff the Fock matrix commutes with `Pᵀ`. -/
theorem hf_rotation_stationary_iff {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.IsHermitian)
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) :
    (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
      HasDerivAt (fun t : ℝ => hfEnergy h V (unitaryRotatedDensity K P t)) 0 0) ↔
      fockMat h V P * Pᵀ = Pᵀ * fockMat h V P := by
  have key : (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
      (trace ((fockMat h V P)ᵀ * (K * P - P * K))).re = 0) ↔
      fockMat h V P * Pᵀ = Pᵀ * fockMat h V P :=
    hf_rotational_stationarity_iff hP h V hh hV
  rw [← key]
  refine forall_congr' fun K => imp_congr_right fun _ => ?_
  have hd := hfEnergy_unitaryRotatedDensity_hasDerivAt h V K P
  constructor
  · intro hZero
    exact hd.unique hZero
  · intro hZero
    rw [hZero] at hd
    exact hd

end Coelestis.MeanField
