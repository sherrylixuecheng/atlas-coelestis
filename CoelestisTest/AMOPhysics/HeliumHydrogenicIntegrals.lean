import Coelestis.AMOPhysics.HeliumHydrogenicIntegrals

/-!
# Tests for AM-56 · One-electron integrals of the hydrogenic 1s orbital

1. **Non-vacuity**: every theorem needs only `ζ > 0`; `ζ = 1` (hydrogen) and the helium optimum
   `ζ = 27/16` qualify.
2. **Known answer (orbital)**: `ψ₁(0) = 1/√π`, the hydrogen 1s amplitude at the nucleus.
3. **Known answer (hydrogen)**: for `ζ = Z = 1`, kinetic `1/2` and nuclear attraction `−1`, so the
   one-electron energy is `−1/2` Hartree.
4. **Known answer (helium)**: for `Z = 2`, `ζ = 27/16`, the one-electron parts plus the repulsion
   `(5/8)ζ` give `−729/256` Hartree, the AM-56 optimum.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.AM56IntegralsTest

open Real

/-- Test 2: `ψ₁(0) = 1/√π`. -/
example : hydrogenic1s 1 0 = 1 / √π := by
  simp [hydrogenic1s, Real.sqrt_inv]

/-- Test 3: the hydrogen ground-state energy `⟨T⟩ + ⟨V⟩ = 1/2 − 1 = −1/2`. -/
example : 1 / 2 * (∫ x, ‖fderiv ℝ (hydrogenic1s 1) x‖ ^ 2) +
    ∫ x, hydrogenic1s 1 x ^ 2 * (-1 / ‖x‖) = -1 / 2 := by
  rw [hydrogenic1s_kinetic 1 one_pos, hydrogenic1s_nuclear 1 1 one_pos]
  norm_num

/-- Test 4: helium at the optimal charge. -/
example : 2 * (1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s (27 / 16)) x‖ ^ 2) +
    2 * (∫ x, hydrogenic1s (27 / 16) x ^ 2 * (-2 / ‖x‖)) + 5 / 8 * (27 / 16) =
      -(729 / 256) := by
  rw [helium_trial_energy_one_electron 2 (27 / 16) (by norm_num)]
  exact helium_effective_charge.1

/-- Test 1: the normalization at the helium optimum. -/
example : ∫ x, hydrogenic1s (27 / 16) x ^ 2 = 1 := hydrogenic1s_normalized _ (by norm_num)

end Coelestis.AMOPhysics.AM56IntegralsTest
