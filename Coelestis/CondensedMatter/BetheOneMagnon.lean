import Mathlib

/-!
# Periodic one-magnon Bethe wave (CD-44)

Use the one-spin-flip coordinate Hamiltonian of the periodic spin-1/2 XXX
chain, with the fully polarized energy subtracted and exchange coupling (J).
The coordinate is an integer lift of a site on a ring of length (L>0).
The root condition (z^L=1) makes the plane wave periodic. The two adjacent
coordinate shifts multiply the wave by (z) and (z^{-1}).
The reduction from the full spin Hamiltonian and the scattering of two or more
magnons are outside this result.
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
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, zero_pow hL.ne'] at hRoot
    exact zero_ne_one hRoot
  refine ⟨?_, zpow_zero z, ?_⟩
  · intro x
    change z ^ (x + (L : ℤ)) = z ^ x
    rw [zpow_add₀ hz, zpow_natCast, hRoot, mul_one]
  · intro x
    rw [xxxOneMagnon, show x - 1 = x + (-1) by omega,
      zpow_add₀ hz, zpow_add₀ hz, zpow_neg, zpow_one]
    ring

end Coelestis.CondensedMatter
