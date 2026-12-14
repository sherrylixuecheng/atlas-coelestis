import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Lie.OfAssociative

/-!
# QM-05 · Quantum virial theorem, finite-dimensional / bounded-operator version (proof)

**Theory.** In a stationary state of `H = T + V` the kinetic energy and the virial of the potential
are related by `2⟨T⟩ = ⟨x·∇V⟩` (Fock 1930); for a potential homogeneous of degree `k`,
`2⟨T⟩ = k⟨V⟩`. Both follow from the hypervirial theorem `⟨ψ, [H, A] ψ⟩ = 0`.

**Setting.** A complex Hilbert space `E` (any `InnerProductSpace ℂ E` with `CompleteSpace E`; every
finite-dimensional space such as `ℂⁿ` is one) and bounded operators `E →L[ℂ] E`. The Hamiltonian is
self-adjoint (`IsSelfAdjoint`, as in lean_dft's `QM.Finite.HellmannFeynman`, which QM-04 imports), and
`ψ` is an eigenvector: `H ψ = E ψ` with real energy `E` (here `energy`). Expectation values are the
complex numbers `⟨ψ, A ψ⟩ = inner ℂ ψ (A ψ)`; they are real when `A` is self-adjoint. The commutator is
Mathlib's ring bracket `⁅H, A⁆ = H A - A H`. The results needing `⟨ψ, H ψ⟩ = E` assume `‖ψ‖ = 1`.

**Why the commutator is a hypothesis.** In the continuum the virial theorem comes from
`[H, x·p] = iħ (x·∇V − 2T)` for `H = T + V`, `T = p²/2m`, which follows from the canonical commutation
relation `[x, p] = iħ`. No pair of `n × n` matrices satisfies `[x, p] = iħ·1`: the trace of the left side
is `0` and of the right side `iħn`. (More generally no bounded operators on any Hilbert space satisfy it,
by the Wielandt–Wintner theorem.) So the identity cannot be derived inside this setting. Instead the
operators `D` (playing the dilation generator `x·p`) and `W` (playing the virial `x·∇V`) are arbitrary,
and the relation `⁅T + V, D⁆ = (iħ) • (W − 2T)` is an explicit hypothesis `hComm` (with `ħ ≠ 0`; the
sign convention does not affect the conclusions). A homogeneous potential of degree `k` (Euler's
relation `x·∇V = kV`) is likewise the hypothesis `W = k • V`.

**Results.**
1. `hypervirial`: for self-adjoint `H`, an eigenvector `ψ` and any operator `A`, `⟨ψ, [H, A] ψ⟩ = 0`.
2. `virial_theorem`: under `hComm`, `2⟨T⟩ = ⟨W⟩` in every eigenstate.
3. `virial_homogeneous`: if also `W = k V`, then `2⟨T⟩ = k⟨V⟩`.
4. `virial_energy_potential` / `virial_energy_kinetic`: for a normalized eigenstate,
   `E = (1 + k/2)⟨V⟩`, and for `k ≠ 0`, `E = (1 + 2/k)⟨T⟩`.
5. Special cases: Coulomb (`k = −1`) gives `⟨T⟩ = −E` (`virial_coulomb`); harmonic (`k = 2`) gives
   `⟨T⟩ = ⟨V⟩` (`virial_harmonic`).

**Not covered here.** The continuum theorem itself: unbounded `T = −Δ/2` and `V` on `L²(ℝ³ᴺ)`, the
derivation of `[H, x·p]` from the canonical commutation relation, domain questions (`ψ` in the domain of
`x·p`, where the hypervirial argument can fail for non-normalizable or boundary-sensitive states),
Fock's scaling derivation, and the time-averaged virial theorem for non-stationary states.

Proofs of the statements in `CoelestisStatements/QuantumFoundations/Virial.lean`, under the same
names. **Proof sketch.** Hypervirial: `⟨ψ, H A ψ⟩ = ⟨H ψ, A ψ⟩ = E⟨ψ, A ψ⟩` by self-adjointness and
`⟨ψ, A H ψ⟩ = E⟨ψ, A ψ⟩` by the eigenvalue equation, so the two cancel. Virial: apply this to `A = D`,
substitute `hComm` and divide by `iħ ≠ 0`. The homogeneous and energy forms are algebra with
`E = ⟨ψ, (T + V) ψ⟩ = ⟨T⟩ + ⟨V⟩` for normalized `ψ`. No library lemma is reused beyond Mathlib: neither
lean_dft nor FormalChem has a hypervirial or quantum virial lemma (FormalChem's
`lj2d_stationary_virial_zero` is a classical Lennard-Jones statement).
-/

namespace Coelestis.QuantumFoundations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Hypervirial theorem.** In an eigenstate of a self-adjoint `H`, the commutator of `H` with any
operator `A` has zero expectation value. -/
theorem hypervirial (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (ψ : E) (energy : ℝ) (hEig : H ψ = (energy : ℂ) • ψ) :
    inner ℂ ψ (⁅H, A⁆ ψ) = 0 := by
  have hsym : inner ℂ ψ (H (A ψ)) = inner ℂ (H ψ) (A ψ) :=
    (hH.isSymmetric ψ (A ψ)).symm
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, inner_sub_right, hsym, hEig, map_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, sub_self]

/-- **Virial theorem.** If `[T + V, D] = iħ (W − 2T)`, then `2⟨T⟩ = ⟨W⟩` in every eigenstate of
`T + V`. -/
theorem virial_theorem (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V))
    (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (ψ : E) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    2 * inner ℂ ψ (T ψ) = inner ℂ ψ (W ψ) := by
  have h := hypervirial (T + V) D hH ψ energy hEig
  rw [hComm, smul_apply, inner_smul_right, sub_apply,
    inner_sub_right, smul_apply, two_nsmul, inner_add_right] at h
  have hc : (hbar : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hHbar) Complex.I_ne_zero
  have h2 := (mul_eq_zero.mp h).resolve_left hc
  linear_combination -h2

/-- **Virial theorem, homogeneous potential.** If moreover `W = k V` (a potential homogeneous of
degree `k`), then `2⟨T⟩ = k⟨V⟩`. -/
theorem virial_homogeneous (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V))
    (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (k : ℝ) (hW : W = (k : ℂ) • V)
    (ψ : E) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    2 * inner ℂ ψ (T ψ) = k * inner ℂ ψ (V ψ) := by
  rw [virial_theorem T V D W hH hbar hHbar hComm ψ energy hEig, hW,
    smul_apply, inner_smul_right]

omit [CompleteSpace E] in
/-- For a normalized eigenstate, the energy is `⟨T⟩ + ⟨V⟩`. -/
private theorem energy_eq (T V : E →L[ℂ] E) (ψ : E) (hψ : ‖ψ‖ = 1) (energy : ℝ)
    (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    (energy : ℂ) = inner ℂ ψ (T ψ) + inner ℂ ψ (V ψ) := by
  rw [← inner_add_right, ← add_apply, hEig, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hψ, mul_one]

/-- **Energy from the potential.** For a normalized eigenstate with energy `E`,
`E = (1 + k/2)⟨V⟩`. -/
theorem virial_energy_potential (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V))
    (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (k : ℝ) (hW : W = (k : ℂ) • V)
    (ψ : E) (hψ : ‖ψ‖ = 1) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    (energy : ℂ) = (1 + k / 2) * inner ℂ ψ (V ψ) := by
  have h := virial_homogeneous T V D W hH hbar hHbar hComm k hW ψ energy hEig
  rw [energy_eq T V ψ hψ energy hEig]
  linear_combination h / 2

/-- **Energy from the kinetic energy.** For `k ≠ 0` and a normalized eigenstate with energy `E`,
`E = (1 + 2/k)⟨T⟩`. -/
theorem virial_energy_kinetic (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V))
    (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (k : ℝ) (hk : k ≠ 0) (hW : W = (k : ℂ) • V)
    (ψ : E) (hψ : ‖ψ‖ = 1) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    (energy : ℂ) = (1 + 2 / k) * inner ℂ ψ (T ψ) := by
  have h := virial_homogeneous T V D W hH hbar hHbar hComm k hW ψ energy hEig
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [energy_eq T V ψ hψ energy hEig]
  field_simp
  linear_combination -h

/-- **Coulomb case** (`k = −1`). For a normalized eigenstate, `⟨T⟩ = −E`. -/
theorem virial_coulomb (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V))
    (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (hW : W = (-1 : ℂ) • V)
    (ψ : E) (hψ : ‖ψ‖ = 1) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    inner ℂ ψ (T ψ) = -(energy : ℂ) := by
  have h := virial_energy_kinetic T V D W hH hbar hHbar hComm (-1) (by norm_num)
    (by rw [hW]; norm_num) ψ hψ energy hEig
  rw [h]; push_cast; ring

/-- **Harmonic case** (`k = 2`). In every eigenstate, `⟨T⟩ = ⟨V⟩`. -/
theorem virial_harmonic (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V))
    (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (hW : W = (2 : ℂ) • V)
    (ψ : E) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    inner ℂ ψ (T ψ) = inner ℂ ψ (V ψ) := by
  have h := virial_homogeneous T V D W hH hbar hHbar hComm 2 (by rw [hW]; norm_num)
    ψ energy hEig
  push_cast at h
  linear_combination h / 2

end Coelestis.QuantumFoundations
