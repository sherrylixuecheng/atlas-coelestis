import CsdLean4.Mathlib.QuantumInfo.PhaseEstimation
import Mathlib.Tactic

/-!
# Phase kickback and exact phase-estimation readout for a dyadic phase k/2ᵗ

**Theory.** In quantum phase estimation with a `t`-qubit counting register (`T = 2ᵗ` levels),
an eigenvector `v` of a unitary `U` with eigenvalue `e^{2πi k/2ᵗ}`, `k < 2ᵗ`, kicks back the
phase `e^{2πi k j/2ᵗ}` onto the register branch `|j⟩` when `U^j` is applied to `v`. The
amplitudes `(1/√2ᵗ) e^{2πi k j/2ᵗ}` form exactly column `k` of the normalized Fourier matrix,
so the inverse quantum Fourier transform returns `|k⟩` and the readout is `k` with
probability `1`.

**Setting and assumptions.** `U` is any square complex matrix on a finite index type `ι`
(unitarity is not needed for these identities), `v : ι → ℂ`, and the eigen-equation
`U v = e^{2πi k/2ᵗ} v` with `k < 2ᵗ` is the hypothesis `hEig`. For the register readout the
eigenvector is nonzero (`hv`). The counting register, the Fourier matrix (sign convention
`F j k = (1/√T) ω^{jk}`, `ω = e^{+2πi/T}`), the column `phaseColumn`, the phase state
`phaseStateR` and the Born probability `prob` are the imported csd-lean4 definitions of QI-140
(namespace `QuantumInfo`), used unchanged.

**Results.**
* `pow_mulVec_of_eigen`: `U v = c v` implies `U^n v = cⁿ v`.
* `exp_phase_eq_qftω_pow`: `e^{2πi k/2ᵗ} = ω_{2ᵗ}^k`.
* `kickback_eq_phaseColumn` (headline a): `U^j v = (√2ᵗ · phaseColumn (2ᵗ) k j) v` for every
  `j < 2ᵗ`, i.e. the kicked-back phase is `√2ᵗ` times the Fourier-column amplitude.
* `phaseStateR_eq_phaseColumn`: the phase state with amplitudes `(1/√2ᵗ) e^{2πi k j/2ᵗ}` is
  `phaseColumn (2ᵗ) k`.
* `phase_estimation_exact_dyadic` (headline b): reading that state after the inverse QFT gives
  `k` with probability `1`.
* `kickback_register_readout`: any register state whose amplitudes `ψ j` satisfy
  `U^j v = (√2ᵗ ψ j) v` for a nonzero eigenvector `v` is `phaseColumn (2ᵗ) k`, and is read
  as `k` with probability `1`.

**Proof sketch.** Induction gives `U^j v = (e^{2πi k/2ᵗ})^j v = ω^{kj} v`, and
`√T · (1/√T) ω^{jk} = ω^{jk}`. The phase state agrees with the Fourier column coordinatewise.
The readout is the imported `QuantumInfo.phase_estimation_exact`. For the register statement,
compare one nonzero coordinate of `v` and cancel `√2ᵗ ≠ 0`.

**Not covered.** The tensor-product circuit form (Hadamards on the register, controlled-`U^{2^m}`
gates acting on register ⊗ system, and the factorisation of the joint state into the phase state
times `v`); unitarity of `U`; phases that are not multiples of `1/2ᵗ` (the imported `4/π²`
bound QI-140.3 covers the phase state but no kickback bridge is given here); success
amplification and superpositions of several eigenvectors.

Sources to be checked: Kitaev 1995; Cleve, Ekert, Macchiavello, Mosca 1998 (existing keys of
QI-140); Nielsen and Chuang, section 5.2.

Catalogue id: QI-141 (extension of QI-140). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QuantumInfo
open scoped Matrix

/-- An eigenvector of `U` with eigenvalue `c` is an eigenvector of `U^n` with eigenvalue `cⁿ`. -/
theorem pow_mulVec_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (v : ι → ℂ) (c : ℂ) (hEig : U *ᵥ v = c • v) (n : ℕ) :
    (U ^ n) *ᵥ v = c ^ n • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
  | succ n ih =>
    rw [pow_succ', pow_succ, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hEig, smul_smul]

/-- The eigenvalue `e^{2πi k/2ᵗ}` is the `k`-th power of the Fourier root `ω_{2ᵗ} = e^{2πi/2ᵗ}`. -/
theorem exp_phase_eq_qftω_pow (t k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (2 : ℂ) ^ t) = qftω (2 ^ t) ^ k := by
  rw [qftω, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Phase kickback onto a Fourier column (headline a).** If `U v = e^{2πi k/2ᵗ} v` with
`k < 2ᵗ`, then for every counting index `j < 2ᵗ`, `U^j v = (√2ᵗ · phaseColumn (2ᵗ) k j) v`:
the phase picked up on branch `|j⟩` is `√2ᵗ` times the amplitude of column `k` of the
normalized Fourier matrix. -/
theorem kickback_eq_phaseColumn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} {v : ι → ℂ} {t k : ℕ} (hk : k < 2 ^ t)
    (hEig : U *ᵥ v = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (2 : ℂ) ^ t) • v)
    (j : Fin (2 ^ t)) :
    (U ^ (j : ℕ)) *ᵥ v
      = ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ) * phaseColumn (2 ^ t) ⟨k, hk⟩ j) • v := by
  have hsqrt : (Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos t)))
  rw [pow_mulVec_of_eigen U v _ hEig, phaseColumn_apply]
  congr 1
  rw [exp_phase_eq_qftω_pow, ← pow_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  congr 1
  exact Nat.mul_comm _ _

/-- Coordinates of the imported phase state `phaseStateR`. -/
private lemma phaseStateR_coord (T : ℕ) [NeZero T] (φ : ℝ) (x : Fin T) :
    phaseStateR T φ x
      = (Real.sqrt T : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑φ * ↑(x : ℕ)) := by
  rw [phaseStateR, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sum_coord]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [WithLp.ofLp_smul, Pi.smul_apply, basisState_apply, if_pos rfl, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [WithLp.ofLp_smul, Pi.smul_apply, basisState_apply, if_neg (fun h => hb h.symm),
      smul_eq_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The register state with amplitudes `(1/√2ᵗ) e^{2πi k j/2ᵗ}` (the imported phase state at
`φ = k/2ᵗ`) is column `k` of the normalized Fourier matrix. -/
theorem phaseStateR_eq_phaseColumn {t k : ℕ} (hk : k < 2 ^ t) :
    phaseStateR (2 ^ t) ((k : ℝ) / 2 ^ t) = phaseColumn (2 ^ t) ⟨k, hk⟩ := by
  apply PiLp.ext
  intro x
  rw [phaseStateR_coord, phaseColumn_apply]
  congr 1
  rw [show ((⟨k, hk⟩ : Fin (2 ^ t)) : ℕ) = k from rfl, qftω, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Exact readout of a dyadic phase (headline b).** After the inverse QFT, the phase state
with amplitudes `(1/√2ᵗ) e^{2πi k j/2ᵗ}` is read as `k` with probability `1`. -/
theorem phase_estimation_exact_dyadic {t k : ℕ} (hk : k < 2 ^ t) :
    prob (applyQFTinv (2 ^ t) (phaseStateR (2 ^ t) ((k : ℝ) / 2 ^ t))) ⟨k, hk⟩ = 1 := by
  rw [phaseStateR_eq_phaseColumn hk]
  exact phase_estimation_exact (2 ^ t) ⟨k, hk⟩

/-- **Kickback register readout.** Let `v ≠ 0` satisfy `U v = e^{2πi k/2ᵗ} v` with `k < 2ᵗ`. A
register state `ψ` whose amplitudes record the kicked-back phases, `U^j v = (√2ᵗ ψ j) v` for all
`j`, is column `k` of the normalized Fourier matrix, and the inverse QFT reads it as `k` with
probability `1`. -/
theorem kickback_register_readout {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} {v : ι → ℂ} {t k : ℕ} (hk : k < 2 ^ t)
    (hEig : U *ᵥ v = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (2 : ℂ) ^ t) • v)
    (hv : v ≠ 0) (ψ : EuclideanSpace ℂ (Fin (2 ^ t)))
    (hKick : ∀ j : Fin (2 ^ t),
      (U ^ (j : ℕ)) *ᵥ v = ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ) * ψ j) • v) :
    ψ = phaseColumn (2 ^ t) ⟨k, hk⟩ ∧ prob (applyQFTinv (2 ^ t) ψ) ⟨k, hk⟩ = 1 := by
  have hsqrt : (Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos t)))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hvi : v i ≠ 0 := by simpa using hi
  have hψ : ψ = phaseColumn (2 ^ t) ⟨k, hk⟩ := by
    apply PiLp.ext
    intro j
    have h := congrFun ((hKick j).symm.trans (kickback_eq_phaseColumn hk hEig j)) i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hsqrt (mul_right_cancel₀ hvi h)
  refine ⟨hψ, ?_⟩
  rw [hψ]
  exact phase_estimation_exact (2 ^ t) ⟨k, hk⟩

end Coelestis.QuantumInformation
