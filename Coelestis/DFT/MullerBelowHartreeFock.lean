import Coelestis.DFT.MullerFunctional

/-!
# DF-36 / DF-13 · The finite Müller energy lies below the Hartree–Fock energy

Same integrals and index convention as `mullerEnergy` and `hfEnergy`. The exchange form is
`X(A,B) = ½ Re Σ V_{ij,kl} A_il B_jk`. If it is nonnegative on pairs of positive semidefinite
matrices, then for a positive semidefinite `γ` with `√γ ≤ 1` the Müller energy is at most the
Hartree–Fock energy; no idempotency is needed. With `s = √γ`,
`E_HF − E_M = X(s,s) − X(γ,γ) = X(s − γ, s) + X(γ, s − γ)` and
`s − γ = (1 − s) s (1 − s) + s (1 − s) s` is positive semidefinite.

For positive semidefinite `γ`, `√γ ≤ 1` is equivalent to the usual `γ ≤ 1` by monotonicity of the
square root; that step is not proved here. The continuum functional of DF-13 is outside scope.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Matrix
open scoped ComplexOrder MatrixOrder

variable {M : ℕ}

/-- The exchange form `½ Re Σ V_{ij,kl} A_il B_jk`. -/
noncomputable def exchangeForm (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (A B : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (2⁻¹ * ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * (A i l * B j k)).re

private theorem exchangeForm_sub_left (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (A A' B : Matrix (Fin M) (Fin M) ℂ) :
    exchangeForm V (A - A') B = exchangeForm V A B - exchangeForm V A' B := by
  simp only [exchangeForm, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    Complex.sub_re]

private theorem exchangeForm_sub_right (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (A B B' : Matrix (Fin M) (Fin M) ℂ) :
    exchangeForm V A (B - B') = exchangeForm V A B - exchangeForm V A B' := by
  simp only [exchangeForm, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]

private theorem hf_sub_muller (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (γ : Matrix (Fin M) (Fin M) ℂ) :
    QM.ManyBody.hfEnergy h V γ - mullerEnergy h V γ =
      exchangeForm V (CFC.sqrt γ) (CFC.sqrt γ) - exchangeForm V γ γ := by
  simp only [mullerEnergy, QM.ManyBody.hfEnergy, QM.ManyBody.pairForm, exchangeForm, mul_sub,
    Finset.sum_sub_distrib, Complex.add_re, Complex.sub_re]
  ring

/-- **Müller below Hartree–Fock, finite form.** -/
theorem mullerEnergy_le_hfEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hExchange : ∀ A B : Matrix (Fin M) (Fin M) ℂ, A.PosSemidef → B.PosSemidef →
      0 ≤ exchangeForm V A B)
    {γ : Matrix (Fin M) (Fin M) ℂ} (hγ : γ.PosSemidef)
    (hSqrt : (1 - CFC.sqrt γ).PosSemidef) :
    mullerEnergy h V γ ≤ QM.ManyBody.hfEnergy h V γ := by
  have hs : (CFC.sqrt γ).PosSemidef := (CFC.sqrt_nonneg γ).posSemidef
  have hsq : CFC.sqrt γ * CFC.sqrt γ = γ := CFC.sqrt_mul_sqrt_self γ hγ.nonneg
  have hdiff := hf_sub_muller h V γ
  generalize CFC.sqrt γ = s at hs hsq hdiff hSqrt
  have hPos : (s - γ).PosSemidef := by
    have h1 := hs.conjTranspose_mul_mul_same (1 - s)
    have h2 := hSqrt.conjTranspose_mul_mul_same s
    rw [hSqrt.isHermitian.eq] at h1
    rw [hs.isHermitian.eq] at h2
    have he : s - γ = (1 - s) * s * (1 - s) + s * (1 - s) * s := by
      rw [← hsq]
      noncomm_ring
    rw [he]
    exact h1.add h2
  have h3 := hExchange (s - γ) s hPos hs
  have h4 := hExchange γ (s - γ) hγ hPos
  rw [exchangeForm_sub_left] at h3
  rw [exchangeForm_sub_right] at h4
  linarith

end Coelestis.DFT
