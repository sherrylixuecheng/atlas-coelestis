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

/-!
## Tests for the restricted Lorentz momentum orbits (QF-02)

Non-vacuity: the unit rest momentum `e₀` satisfies the hypotheses of the
timelike orbit theorem and of `momentum_orbit_iff`, and `e₃` satisfies those of
the spacelike representative theorem.
Known answers: `e₀` and `-e₀` lie in different orbits (time reversal is not in
`SO⁺(1,3)`), while the spacelike vectors `e₃` and `(-1) • e₃` lie in one orbit
(a half-turn about another axis). The null representative `e₀ + e₃` is null.
-/

open Lorentz.Vector

namespace Coelestis.QuantumFieldTheory.Test

set_option autoImplicit false

private lemma e0_sq :
    ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0), Lorentz.Vector.basis (d := 3) (Sum.inl 0)⟫ₘ =
      1 := by
  rw [minkowskiProduct_basis_left]
  simp

private lemma e3_sq :
    ⟪Lorentz.Vector.basis (d := 3) (Sum.inr 2), Lorentz.Vector.basis (d := 3) (Sum.inr 2)⟫ₘ =
      -1 := by
  rw [minkowskiProduct_basis_left]
  simp

private lemma e0_ne_zero : Lorentz.Vector.basis (d := 3) (Sum.inl 0) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Lorentz.Vector 3 => v (Sum.inl 0)) h
  simp at h0

/-- Non-vacuity: `e₀` and itself satisfy every hypothesis of the timelike orbit theorem. -/
example : ∃ Λ : LorentzGroup.restricted 3,
    Λ.1 • Lorentz.Vector.basis (d := 3) (Sum.inl 0) = Lorentz.Vector.basis (d := 3) (Sum.inl 0) :=
  restricted_orbit_timelike _ _ (by rw [e0_sq]; norm_num) rfl Iff.rfl

/-- Non-vacuity: `e₃` satisfies the hypotheses of the spacelike representative theorem. -/
example : ∃ Λ : LorentzGroup.restricted 3,
    Λ.1 • ((1 : ℝ) • Lorentz.Vector.basis (d := 3) (Sum.inr 2)) =
      Lorentz.Vector.basis (d := 3) (Sum.inr 2) :=
  restricted_orbit_spacelike_representative _ 1 one_pos (by rw [e3_sq]; norm_num)

/-- Known answer: the null representative `e₀ + e₃` has zero Minkowski square. -/
example :
    ⟪Lorentz.Vector.basis (d := 3) (Sum.inl 0) + Lorentz.Vector.basis (d := 3) (Sum.inr 2),
      Lorentz.Vector.basis (d := 3) (Sum.inl 0) + Lorentz.Vector.basis (d := 3) (Sum.inr 2)⟫ₘ =
      0 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]
  norm_num [Lorentz.Vector.basis_apply]

/-- Known answer: `e₀` and `-e₀` are not related by any restricted Lorentz transformation. -/
example : ¬ ∃ Λ : LorentzGroup.restricted 3,
    Λ.1 • Lorentz.Vector.basis (d := 3) (Sum.inl 0) =
      -Lorentz.Vector.basis (d := 3) (Sum.inl 0) := by
  rw [momentum_orbit_iff _ _ e0_ne_zero (neg_ne_zero.mpr e0_ne_zero)]
  rintro ⟨-, hSign⟩
  have hPos := (hSign (by rw [e0_sq]; norm_num)).mp
    (by
      change 0 < (Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inl 0)
      simp)
  change 0 < (-Lorentz.Vector.basis (d := 3) (Sum.inl 0)) (Sum.inl 0) at hPos
  norm_num at hPos

/-- Known answer: `e₃` and `(-1) • e₃` lie in one restricted Lorentz orbit. -/
example : ∃ Λ : LorentzGroup.restricted 3,
    Λ.1 • Lorentz.Vector.basis (d := 3) (Sum.inr 2) =
      (-1 : ℝ) • Lorentz.Vector.basis (d := 3) (Sum.inr 2) := by
  have hne : Lorentz.Vector.basis (d := 3) (Sum.inr 2) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Lorentz.Vector 3 => v (Sum.inr 2)) h
    simp at h0
  have hne' : (-1 : ℝ) • Lorentz.Vector.basis (d := 3) (Sum.inr 2) ≠ 0 :=
    smul_ne_zero (by norm_num) hne
  rw [momentum_orbit_iff _ _ hne hne']
  refine ⟨by rw [minkowskiProduct_smul_self, e3_sq]; norm_num, fun hCausal => ?_⟩
  rw [e3_sq] at hCausal
  norm_num at hCausal

end Coelestis.QuantumFieldTheory.Test
