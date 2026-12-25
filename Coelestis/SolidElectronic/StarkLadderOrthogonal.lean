import Coelestis.SolidElectronic.StarkStateSummability
import CoelestisShared.StarkBasis

/-!
# Orthogonality of the square-summable Wannier–Stark ladder (supporting module, used by BS-45)

The product of two Bessel eigenstates is absolutely summable. Subtract the
site equations after multiplying by the opposite eigenstate, conjugating the
first equation. The hopping terms give a discrete Wronskian difference,
whose bilateral sum vanishes by translating the index. Distinct ladder
energies therefore give orthogonal states in `ℓ²(ℤ)`.
-/

set_option autoImplicit false
open Complex
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Coelestis.SolidElectronic

/-- The Bessel eigenfunction as a vector in the lattice Hilbert space. -/
noncomputable def starkL2State (t Δ : ℝ) (n : ℤ) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨starkState t Δ n, memℓp_gen (by
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num]
    simpa only [Real.rpow_natCast] using stark_state_summable_sq t Δ n)⟩

/-- Distinct Bessel rungs have zero overlap, by summing the discrete
Wronskian identity over the entire lattice. -/
theorem stark_overlap_eq_zero (t Δ : ℝ) (hΔ : Δ ≠ 0) (n k : ℤ) (hnk : n ≠ k) :
    (∑' m : ℤ, conj (starkState t Δ n m) * starkState t Δ k m) = 0 :=
  CoelestisShared.StarkBasis.stark_overlap_eq_zero t Δ hΔ n k hnk

/-- The Wannier–Stark ladder forms a pairwise orthogonal family in the
site Hilbert space. -/
theorem stark_l2_orthogonal (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    Pairwise (fun n k : ℤ => ⟪starkL2State t Δ n, starkL2State t Δ k⟫_ℂ = 0) :=
  CoelestisShared.StarkBasis.stark_l2_orthogonal t Δ hΔ

end Coelestis.SolidElectronic
