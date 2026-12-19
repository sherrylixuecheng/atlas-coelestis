import Coelestis.QuantumFieldTheory.RindlerKMS
import CoelestisTest.QuantumFieldTheory.ScalarNetFixture

/-! The one-dimensional scalar net realizes the geometric modular hypothesis.
Its proper-time flow is the identity, including at acceleration `2π`, where
the rescaled strip is the unit strip. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Hilbert6 Coelestis.QuantumFieldTheory Hilbert6.AQFT Hilbert6.AQFT.HaagKastler
  Hilbert6.GNS Hilbert6.Modular
open CoelestisTest.QuantumFieldTheory.ScalarNetFixture
open scoped ComplexConjugate

set_option maxHeartbeats 800000 in
example :
    let M := trivialHaagKastlerNet.regionVonNeumann scalarRepresentation rightWedge
    IsKMSState (fun _ => StarAlgEquiv.refl ℂ (modularAlgebra M)) 1
      (vectorState (modularAlgebra M) (1 : ℂ) (by simp)) := by
  let hM := (trivialHaagKastlerNet.regionVonNeumann_isVonNeumannSet
    scalarRepresentation rightWedge).2
  have hC (z : ℂ) : scalarConjugation (scalarConjugation z) = z :=
    Complex.conj_conj z
  let U : InhomogeneousLorentzGroup →* (ℂ ≃ₗᵢ[ℂ] ℂ) := 1
  have hBoost (t : ℝ) :
      modularUnitaryGroup hM one_is_cyclic_separating scalarConjugation hC t =
        U (wedgeBoost (-(2 * Real.pi * t))) := by
    ext z
    have hZ : z = z • (1 : ℂ) := by simp
    nth_rw 1 [hZ]
    rw [map_smul, modularUnitaryGroup_apply_self]
    simp [U]
  obtain ⟨α, _, hAction, hKMS⟩ := rightWedge_kms_of_modular_boost U one_is_cyclic_separating
    scalarConjugation hC (by simp) (2 * Real.pi) (by positivity) hBoost
  have hFlow : α = fun _ => StarAlgEquiv.refl ℂ _ := by
    funext t
    apply StarAlgEquiv.ext
    intro x
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    simpa [U] using hAction t x z
  have hWidth : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  simpa only [hFlow, hWidth] using hKMS

end CoelestisTest.QuantumFieldTheory
