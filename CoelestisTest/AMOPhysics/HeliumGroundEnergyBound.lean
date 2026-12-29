import Coelestis.AMOPhysics.HeliumGroundEnergyBound

/-!
# Tests for AM-56 · variational upper bound for the helium-like ground energy

1. **Non-vacuity**: the admissible class is nonempty (`Ψ_1`, `Ψ_{27/16}`), and `Z = 2 > 5/16`.
2. **Known answer (normalization bites)**: the zero function is not admissible.
3. **Known answer (energy functional)**: `ℰ_Z(0) = 0`, and a constant wave function has zero
   kinetic density.
4. **Known answer (trial state)**: `Ψ_ζ(0, 0) = ζ³/π`.
5. **Known answer (helium)**: `ℰ_2(Ψ_{27/16}) = −729/256` and `E₀(2) ≤ −729/256`.
6. **Known answer (`Z = 1`, H⁻)**: the optimal charge `11/16` gives `E₀(1) ≤ −121/256`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.AM56GroundEnergyTest

open MeasureTheory Real

/-- Test 1: the admissible class is nonempty. -/
example : HeliumAdmissible (hydrogenicProduct 1) := hydrogenicProduct_admissible 1 one_pos

example : HeliumAdmissible (hydrogenicProduct (27 / 16)) :=
  hydrogenicProduct_admissible _ (by norm_num)

example : (5 / 16 : ℝ) < 2 := by norm_num

/-- Test 2: the zero function fails the normalization. -/
example : ¬ HeliumAdmissible (fun _ => 0) := by
  rintro ⟨-, hnorm, -⟩
  simp at hnorm

/-- Test 3: the energy functional vanishes on the zero function. -/
example (Z : ℝ) : heliumEnergy Z (fun _ => 0) = 0 := by
  simp [heliumEnergy, twoElectronKineticDensity]

/-- Test 3: a constant wave function has zero kinetic density. -/
example (c : ℝ) (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    twoElectronKineticDensity (fun _ => c) p = 0 := by
  simp [twoElectronKineticDensity]

/-- Test 4: the trial state at the nucleus. -/
example (ζ : ℝ) (hζ : 0 < ζ) : hydrogenicProduct ζ (0, 0) = ζ ^ 3 / π := by
  unfold hydrogenicProduct hydrogenic1s
  simp only [norm_zero, mul_zero, Real.exp_zero, mul_one]
  exact Real.mul_self_sqrt (by positivity)

/-- Test 5: helium at the optimal charge. -/
example : heliumEnergy 2 (hydrogenicProduct (27 / 16)) = -(729 / 256) := by
  rw [heliumEnergy_hydrogenicProduct 2 _ (by norm_num)]
  exact helium_effective_charge.1

example : heliumGroundEnergy 2 ≤ ((-(729 / 256) : ℝ) : EReal) := helium_groundEnergy_le_derived

/-- Test 6: `Z = 1` gives `−(11/16)² = −121/256`. -/
example : heliumGroundEnergy 1 ≤ ((-(121 / 256) : ℝ) : EReal) := by
  have h := heliumGroundEnergy_le 1 (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.AMOPhysics.AM56GroundEnergyTest
