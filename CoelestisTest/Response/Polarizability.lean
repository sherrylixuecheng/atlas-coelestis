import Coelestis.Response.Polarizability

/-!
# Tests for RS-02, RS-03 · Static polarizability

1. **The hypotheses can hold together** (the statements are not vacuous): a two-level system with
   gap `Δ > 0` has a non-degenerate ground state, and the off-diagonal transition dipole
   `μ = [[0, m], [conj m, 0]]` is Hermitian for every complex `m`.
2. **Known answer**: for this two-level system (one field direction) the sum-over-states
   polarizability is `α = 2 |m|² / Δ`, the second-order energy is `E⁽²⁾(F) = −|m|² F² / Δ`, and `α`
   is the static polarizability in the sense of `IsStaticPolarizability`.
3. **Definition check**: the reduced resolvent inverts `H₀ − E₀` on the excited states,
   `(H₀ − E₀) R = 1 − |g⟩⟨g|`, and annihilates the ground state.
-/

namespace Coelestis.Response.Test

open Matrix

/-- Test 1: the hypotheses of RS-02.4 and RS-03 are satisfiable together. -/
example : ∃ (e : Fin 2 → ℝ) (μ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
    IsSimpleGround e 0 ∧ ∀ a, (μ a).IsHermitian :=
  ⟨twoLevelEnergies 1, twoLevelDipole 1, twoLevel_ground one_pos, twoLevel_hermitian 1⟩

/-- Test 2b: the second-order energy in the field `F` is `−|m|² F² / Δ`. -/
example (Δ : ℝ) (m : ℂ) (F : Fin 1 → ℝ) :
    secondOrderFieldEnergy (twoLevelEnergies Δ) (twoLevelDipole m) 0 F =
      -(Complex.normSq m * F 0 ^ 2 / Δ) := by
  rw [secondOrderFieldEnergy_eq _ _ _ (twoLevel_hermitian m)]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, twoLevel_alpha]
  ring

/-- Test 2c: `2 |m|² / Δ` is the static polarizability (via RS-02.3), and it is nonnegative for
`Δ > 0` (RS-03.3). -/
example (Δ : ℝ) (hΔ : 0 < Δ) (m : ℂ) :
    IsStaticPolarizability (twoLevelEnergies Δ) (twoLevelDipole m) 0
        (Matrix.of fun _ _ => 2 * Complex.normSq m / Δ) ∧
      0 ≤ 2 * Complex.normSq m / Δ := by
  refine ⟨(isStaticPolarizability_iff _ _ _ (twoLevel_hermitian m) _).mpr ?_, ?_⟩
  · ext a b
    rw [twoLevel_alpha, of_apply]
  · have := sosPolarizability_diag_nonneg _ _ _ (twoLevel_hermitian m) (twoLevel_ground hΔ) 0
    rwa [twoLevel_alpha] at this

/-- The reduced resolvent is inverse on the excited coordinate and zero on the reference. -/
example :
    diagonal (fun n => ((twoLevelEnergies 2 n - twoLevelEnergies 2 0 : ℝ) : ℂ)) *
      reducedResolvent (twoLevelEnergies 2) 0 = 1 - single 0 0 1 :=
  reducedResolvent_inverse _ _ (twoLevel_ground (by norm_num))

example : reducedResolvent (twoLevelEnergies 0) 0 *ᵥ Pi.single 0 1 = 0 :=
  reducedResolvent_mulVec_single _ _

end Coelestis.Response.Test
