import Coelestis.Plasma.VlasovWholeSpaceSupport

/-! PL-113 · The zero-density field admits free characteristics of any starting velocity. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Set

private theorem empty_field_envelope : vlasovWholeSpaceFieldEnvelope 1 0 0 7 = 0 := by
  have hExp : (1 / (((7 : ℝ) + 3) / 3)) ≠ 0 := by norm_num
  simp only [vlasovWholeSpaceFieldEnvelope, Nat.cast_ofNat, mul_zero, Real.zero_rpow hExp,
    zero_mul, add_zero]

/-- The field vanishes identically for the empty phase-space profile. -/
example (x : VlasovVelocity3) :
    vlasovCoulombFieldOfDensity (fun _ => ∫ _ : VlasovVelocity3, (0 : ℝ)) x = 0 := by
  simp [vlasovCoulombFieldOfDensity]

/-- A free characteristic at any starting velocity witnesses the hypotheses and stays at
the initial speed when the time-independent mass and moment bounds are zero. -/
example (v₀ : VlasovVelocity3) :
    ∃ X V : Unit → ℝ → VlasovVelocity3,
      V () 0 = v₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (X ()) (V () s) s ∧
        HasDerivAt (V ()) (vlasovCoulombFieldOfDensity
          (fun _ => ∫ _ : VlasovVelocity3, (0 : ℝ)) (X () s)) s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖V () s‖ ≤ ‖v₀‖ := by
  let X : Unit → ℝ → VlasovVelocity3 := fun _ s => s • v₀
  let V : Unit → ℝ → VlasovVelocity3 := fun _ _ => v₀
  have hCharacteristic (a : Unit) (s : ℝ) :
      HasDerivAt (X a) (V a s) s ∧ HasDerivAt (V a) (vlasovCoulombFieldOfDensity
        (fun _ => ∫ _ : VlasovVelocity3, (0 : ℝ)) (X a s)) s := by
    constructor
    · simpa only [X, V, one_smul] using (hasDerivAt_id' s).smul_const v₀
    · simpa [V, vlasovCoulombFieldOfDensity] using hasDerivAt_const s v₀
  have hSupport := vlasov_whole_space_characteristic_support (fun _ _ _ => 0)
    1 0 0 1 ‖v₀‖ 7 (by norm_num) (by decide)
    (fun _ _ _ _ => by norm_num) (fun _ _ => by simp) (fun _ _ => by simp)
    X V (fun a s _ => hCharacteristic a s) (fun _ => le_rfl)
  exact ⟨X, V, rfl, fun s _ => hCharacteristic () s,
    fun s hs => by simpa only [empty_field_envelope, zero_mul, add_zero] using hSupport () s hs⟩

end CoelestisTest.Plasma
