import Mathlib
import CoelestisStatements.CondensedMatter.BetheAnsatzEigenvector

/-!
# Periodic one-magnon Bethe wave (CD-44)

Use the one-spin-flip coordinate Hamiltonian of the periodic spin-1/2 XXX
chain, with the fully polarized energy subtracted and exchange coupling (J).
The coordinate is an integer lift of a site on a ring of length (L>0).
The root condition (z^L=1) makes the plane wave periodic. The two adjacent
coordinate shifts multiply the wave by (z) and (z^{-1}).
The reduction from the full spin Hamiltonian and the completeness of the plane
waves are in the appended CD-44 restore section; the scattering of two or more
magnons is CD-56.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The shifted XXX coordinate Hamiltonian on the one-magnon sector. -/
noncomputable def xxxOneMagnon (J : ℝ) (ψ : ℤ → ℂ) (x : ℤ) : ℂ :=
  (J : ℂ) / 2 * (ψ (x - 1) + ψ (x + 1) - 2 * ψ x)

/-- A nonzero periodic plane wave and its exact shifted energy. -/
theorem xxxOneMagnon_periodic_eigenpair (L : ℕ) (hL : 0 < L) (J : ℝ)
    (z : ℂ) (hRoot : z ^ L = 1) :
    Function.Periodic (fun x : ℤ => z ^ x) (L : ℤ) ∧
      (fun x : ℤ => z ^ x) 0 = 1 ∧
      ∀ x : ℤ, xxxOneMagnon J (fun y => z ^ y) x =
        ((J : ℂ) / 2 * (z⁻¹ + z - 2)) * z ^ x := by
  sorry

/-! ### CD-44 restore (appended 2026-12-25, Claude Opus 5.5 medium): spin eigenvectors and completeness

The one-magnon spin state of the plane wave `z^x` is the sector state (CD-56) of the coordinate
amplitude `y ↦ z^{y₀}`: its coefficient at the configuration with one down spin at site `x` is
`z^x`, and it vanishes off the one-magnon sector. The sector reduction CD-56.1 at `m = 0`, with
winding invariance from `z^L = 1`, turns the periodic spin-1/2 XXX exchange into the
coordinate operator of `xxxOneMagnon_periodic_eigenpair`; hence each root of `z^L = 1` gives an
eigenvector of the spin Hamiltonian (polarized energy subtracted) with energy
`(J/2)(z⁻¹ + z − 2)`. For `ω = e^{2πi/L}` the `L` plane waves `z = ωᵏ`, `k = 0, …, L−1`, span
the one-magnon sector (discrete Fourier inversion) and are linearly independent, so they form a
basis of it. Multi-magnon scattering is CD-56.
-/

/-- The spin state of the one-magnon plane wave `z^x` on the ring `Fin L`. -/
noncomputable def xxxOneMagnonState (L : ℕ) (z : ℂ) : (Fin L → Bool) → ℂ :=
  xxxSectorState (L := L) (m := 1) (fun y => z ^ (y 0))

/-- The primitive `L`-th root of unity `ω = e^{2πi/L}`. -/
noncomputable def xxxRingRoot (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / L)

/-- The plane-wave state at the single spin flip at site `x` is `z^x`. -/
theorem xxxOneMagnonState_singleFlip {L : ℕ} (z : ℂ) (x : Fin L) :
    xxxOneMagnonState L z (xxxSingleFlip x) = z ^ ((x : ℕ) : ℤ) := by
  sorry

/-- The plane-wave state vanishes off the one-magnon sector. -/
theorem xxxOneMagnonState_off_sector {L : ℕ} (z : ℂ) (s : Fin L → Bool)
    (hs : (xxxDownSites s).card ≠ 1) : xxxOneMagnonState L z s = 0 := by
  sorry

/-- CD-44 composed with CD-56.1: every root of `z^L = 1` gives a nonzero eigenvector of the
periodic spin-1/2 XXX exchange (polarized energy subtracted) in the one-magnon sector, with
energy `(J/2)(z⁻¹ + z − 2)`. -/
theorem xxxOneMagnon_spin_eigenvector (L : ℕ) (hL : 0 < L) (J : ℝ) (z : ℂ) (hRoot : z ^ L = 1) :
    (∀ s : Fin L → Bool, xxxPeriodicExchange (finRotate L) J (xxxOneMagnonState L z) s =
      ((J : ℂ) / 2 * (z⁻¹ + z - 2)) * xxxOneMagnonState L z s) ∧
    xxxOneMagnonState L z (xxxSingleFlip ⟨0, hL⟩) = 1 := by
  sorry

/-- Completeness: every coefficient function supported on the one-magnon sector is the discrete
Fourier superposition of the `L` plane-wave states `z = ωᵏ`. -/
theorem xxxOneMagnon_fourier_complete (L : ℕ) (hL : 0 < L) (Φ : (Fin L → Bool) → ℂ)
    (hΦ : ∀ s, (xxxDownSites s).card ≠ 1 → Φ s = 0) :
    Φ = ∑ k : Fin L, ((L : ℂ)⁻¹ * ∑ y : Fin L,
        Φ (xxxSingleFlip y) * ((xxxRingRoot L ^ (k : ℕ)) ^ (y : ℕ))⁻¹) •
      xxxOneMagnonState L (xxxRingRoot L ^ (k : ℕ)) := by
  sorry

/-- The `L` plane-wave states are linearly independent; with completeness they form a basis of
the one-magnon sector. -/
theorem xxxOneMagnon_fourier_linearIndependent (L : ℕ) (hL : 0 < L) :
    LinearIndependent ℂ (fun k : Fin L => xxxOneMagnonState L (xxxRingRoot L ^ (k : ℕ))) := by
  sorry

end Coelestis.CondensedMatter
