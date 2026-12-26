import CoelestisStatements.DFT.MullerFunctional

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

/-- **Müller below Hartree–Fock, finite form.** -/
theorem mullerEnergy_le_hfEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hExchange : ∀ A B : Matrix (Fin M) (Fin M) ℂ, A.PosSemidef → B.PosSemidef →
      0 ≤ exchangeForm V A B)
    {γ : Matrix (Fin M) (Fin M) ℂ} (hγ : γ.PosSemidef)
    (hSqrt : (1 - CFC.sqrt γ).PosSemidef) :
    mullerEnergy h V γ ≤ QM.ManyBody.hfEnergy h V γ := by
  sorry

end Coelestis.DFT
