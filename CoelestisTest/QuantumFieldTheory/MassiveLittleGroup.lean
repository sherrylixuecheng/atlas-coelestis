import Coelestis.QuantumFieldTheory.MassiveLittleGroup

open Matrix Lorentz Lorentz.SL2C Coelestis.QuantumFieldTheory

private theorem halfTurnParameters : Complex.normSq 0 + Complex.normSq 1 = 1 := by simp

private noncomputable def halfTurn := cayleyKlein 0 1 halfTurnParameters

-- A half-turn about the second spatial axis fixes the mass-two rest momentum.
example :
    (toRestrictedLorentzGroup halfTurn).1 • ((2 : ℝ) • Vector.basis (d := 3) (Sum.inl 0)) =
      (2 : ℝ) • Vector.basis (d := 3) (Sum.inl 0) := by
  apply (massive_rest_spin_stabilizer_iff 2 (by norm_num) halfTurn).mpr
  exact mem_specialUnitaryGroup_iff.mpr
    ⟨cayleyKlein_mem_unitaryGroup _ _ _, Matrix.SpecialLinearGroup.det_coe _⟩

-- The same transformation reverses the third spatial axis.
example : (toLorentzGroup halfTurn).1 (Sum.inr 2) (Sum.inr 2) = -1 := by
  change (cayleyKleinRotation 0 1 halfTurnParameters).1.1 (Sum.inr 2) (Sum.inr 2) = -1
  rw [cayleyKleinRotation_inr_inr]
  simp
