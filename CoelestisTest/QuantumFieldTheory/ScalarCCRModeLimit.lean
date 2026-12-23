import Coelestis.QuantumFieldTheory.ScalarCCRModeLimit

/-! QF-01 supplement · countably many modes `ι = ℕ`, profiles `z = e₀` and
`w = i e₀`, observed through the vacuum amplitude of the vacuum. -/

set_option autoImplicit false

open BosonicLean.Fock Filter
open scoped ComplexConjugate InnerProductSpace Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

/-- The profile `z = e₀` in `ℓ²(ℕ)`. -/
local notation "zMode" => (lp.single 2 (0 : ℕ) (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)

/-- The profile `w = i e₀` in `ℓ²(ℕ)`. -/
local notation "wMode" => (lp.single 2 (0 : ℕ) Complex.I : lp (fun _ : ℕ => ℂ) 2)

/-- The vacuum amplitude `ψ ↦ ψ(0)`. -/
noncomputable def ccrVacuumAmplitude : FormalFock ℕ ℂ →ₗ[ℂ] ℂ where
  toFun ψ := ψ.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Known answer: the antisymmetric pairing `⟪w, z⟫ - ⟪z, w⟫ = -i - i`. -/
theorem ccr_pairing_value : ⟪wMode, zMode⟫_ℂ - ⟪zMode, wMode⟫_ℂ = -2 * Complex.I := by
  rw [lp.inner_single_left, lp.inner_single_left, lp.single_apply_self,
    lp.single_apply_self]
  simp only [RCLike.inner_apply', Complex.conj_I, map_one]
  ring

/-- Known answer: the vacuum amplitude of the vacuum is one. -/
theorem ccr_vacuum_value : ccrVacuumAmplitude (FormalFock.single 0 1) = 1 := by
  simp [ccrVacuumAmplitude]

/-- Witness: along all finite cutoffs the vacuum matrix element of the
commutator tends to `-2i`. -/
example : Tendsto (fun s : Finset ℕ => ccrVacuumAmplitude
      (⁅scalarFieldModes s zMode, scalarFieldModes s wMode⁆ (FormalFock.single 0 1)))
      atTop (𝓝 (-2 * Complex.I)) := by
  have h := scalarFieldModes_commutator_limit zMode wMode (FormalFock.single 0 1)
    ccrVacuumAmplitude
  rwa [ccr_pairing_value, ccr_vacuum_value, mul_one] at h

end CoelestisTest.QuantumFieldTheory
