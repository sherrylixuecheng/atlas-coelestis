import QM.ManyBody.HartreeFockAufbau
import CoelestisStatements.MeanField.AufbauSwapGap

/-!
# MF-09 · No unfilled shells: strict Aufbau gap for interactions positive on antisymmetric pairs

Theory (Bach–Lieb–Loss–Solovej): at an unrestricted Hartree–Fock minimizer
every occupied Fock level lies *strictly* below every unoccupied one when the
two-body interaction is repulsive in the strict sense.

Setting and assumptions: the finite-basis Hartree–Fock functional of
`QM.ManyBody` (one-body matrix `h`, pair-space interaction
`V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ`, conventions
`γ_ij = ⟨c_i† c_j⟩`); `P` is a rank-`N` projection minimizing `E_HF` over
rank-`N` projections (`hmin`); `x` is a normalized occupied orbital
(`Pᵀ x = x`), `y` a normalized unoccupied one (`Pᵀ y = 0`). The interaction is
**positive definite on antisymmetric pair amplitudes** (`hVpair`):
`Re ⟨ψ, V ψ⟩ > 0` for every nonzero `ψ` with `ψ(l, k) = -ψ(k, l)`.

Results: `pairForm_swap_mul_neg_two` computes the exchange-corrected quadratic
term of the determinant swap `Δ = |y⟩⟨y| - |x⟩⟨x|` exactly as
`-½ ⟨ψ, V ψ⟩` with the antisymmetrized pair `ψ = pairWedge y x`
(`ψ(k, l) = y_k x_l - x_k y_l`); `hf_strict_aufbau` combines this with MF-16.1
(`hf_swap_gap`) to give `Re ⟨x, F x⟩ < Re ⟨y, F y⟩`.

Proof sketch: expand `Δ_ik Δ_jl - Δ_il Δ_jk = -conj ψ(i,j) ψ(k,l)`; `ψ ≠ 0`
because contracting with `conj x` returns `y`.

Not covered: interactions only positive semidefinite on pairs (MF-09.1 gives
the non-strict ordering), continuum or infinite bases, restricted HF.

Catalogue id: MF-09 (uses MF-16.1). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix QM.ManyBody Finset

/-- The antisymmetrized pair amplitude `(u ∧ v)(k, l) = u_k v_l - v_k u_l`. -/
def pairWedge {M : ℕ} (u v : Fin M → ℂ) : Fin M × Fin M → ℂ :=
  fun p => u p.1 * v p.2 - v p.1 * u p.2

/-- **Swap interaction as a pair expectation.** For normalized `x, y`, the
exchange-corrected quadratic term of `Δ = |y⟩⟨y| - |x⟩⟨x|` is
`pairForm V Δ Δ = -½ ⟨y ∧ x, V (y ∧ x)⟩`. -/
theorem pairForm_swap_mul_neg_two {M : ℕ} (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    {x y : Fin M → ℂ} (hx1 : star x ⬝ᵥ x = 1) (hy1 : star y ⬝ᵥ y = 1) :
    pairForm V (rankOne y - rankOne x) (rankOne y - rankOne x) * (-2) =
      star (pairWedge y x) ⬝ᵥ (V *ᵥ pairWedge y x) := by
  sorry

/-- **Strict Aufbau (no unfilled shells).** If `V` is positive definite on
antisymmetric pair amplitudes and `P` minimizes the Hartree–Fock energy over
rank-`N` projections, every occupied Fock level lies strictly below every
unoccupied one. -/
theorem hf_strict_aufbau {M N : ℕ} {h P : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hVpair : ∀ ψ : Fin M × Fin M → ℂ, (∀ k l, ψ (l, k) = -ψ (k, l)) → ψ ≠ 0 →
      0 < (star ψ ⬝ᵥ (V *ᵥ ψ)).re)
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPtr : P.trace = N)
    (hmin : ∀ Q : Matrix (Fin M) (Fin M) ℂ, Qᴴ = Q → Q * Q = Q → Q.trace = N →
      hfEnergy h V P ≤ hfEnergy h V Q)
    {x y : Fin M → ℂ} (hx : Pᵀ *ᵥ x = x) (hy : Pᵀ *ᵥ y = 0)
    (hx1 : star x ⬝ᵥ x = 1) (hy1 : star y ⬝ᵥ y = 1) :
    (star x ⬝ᵥ (fockMat h V P *ᵥ x)).re < (star y ⬝ᵥ (fockMat h V P *ᵥ y)).re := by
  sorry

end Coelestis.MeanField
