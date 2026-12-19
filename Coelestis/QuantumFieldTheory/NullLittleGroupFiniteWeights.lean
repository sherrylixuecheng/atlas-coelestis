import Mathlib

/-!
# QF-02 · Finite translation weights of the null little group

In a supplied finite simultaneous weight basis for the commuting translation
subgroup, rotation covariance sends each translation character into the same
finite set of weights. Continuity in the rotation angle makes each such
value constant. The half-turn reverses the translations, and divisibility of
the additive translation plane forces every character to be trivial.
This covers the translation obstruction in a finite weight basis. It does
not construct that basis from a unitary representation, induce the helicity
representation, or classify continuous-spin representations.
-/

set_option autoImplicit false

open Set

namespace Coelestis.QuantumFieldTheory

/-- A rotation of the complex translation coordinate. The spin cover can
parameterize this same action by twice the spin angle. -/
noncomputable def nullLittleTranslationRotate (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * z

/-- Finite joint weights and rotation covariance force the null translations to act trivially. -/
theorem nullLittleGroup_finiteWeights_trivial {n : ℕ}
    (χ : Fin n → AddChar ℂ ℂ) (hχ : ∀ j, Continuous (χ j))
    (R : ℝ → (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hCov : ∀ (θ : ℝ) (z : ℂ) (v : Fin n → ℂ) (j : Fin n),
      χ j (nullLittleTranslationRotate θ z) * R θ v j =
        R θ (fun k => χ k z * v k) j) :
    ∀ (i : Fin n) (z : ℂ), χ i z = 1 := by
  classical
  intro i
  have hEven (z : ℂ) : χ i z = χ i (-z) := by
    let v : Fin n → ℂ := Pi.single i 1
    have hWeight (θ : ℝ) : χ i (nullLittleTranslationRotate θ z) ∈
        Set.range (fun j => χ j z) := by
      let w := nullLittleTranslationRotate θ z
      have hUndo : nullLittleTranslationRotate (-θ) w = z := by
        dsimp [w, nullLittleTranslationRotate]
        rw [← mul_assoc, ← Complex.exp_add]
        rw [show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
          Complex.exp_zero, one_mul]
      have hnv : v ≠ 0 := by
        intro h
        have he := congrFun h i
        simpa [v] using he
      have hnR : R (-θ) v ≠ 0 := by
        intro h
        apply hnv
        exact (R (-θ)).injective (h.trans (map_zero (R (-θ))).symm)
      have hncoord : ∃ j, R (-θ) v j ≠ 0 := by
        by_contra! hz
        exact hnR (funext hz)
      obtain ⟨j, hj⟩ := hncoord
      have hEigen : (fun k => χ k w * v k) = χ i w • v := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [v]
        · simp [v, Pi.single_eq_of_ne hk]
      have he := hCov (-θ) w v j
      rw [hUndo, hEigen, map_smul] at he
      exact ⟨j, mul_right_cancel₀ hj (by simpa only [Pi.smul_apply, smul_eq_mul] using he)⟩
    have hc : Continuous (fun θ => χ i (nullLittleTranslationRotate θ z)) :=
      (hχ i).comp (by unfold nullLittleTranslationRotate; fun_prop)
    have hd : IsDiscrete (Set.range fun j => χ j z) :=
      (Set.finite_range _).isDiscrete
    have hconst := isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn
      (fun θ _ => hWeight θ) (x := (0 : ℝ)) (y := Real.pi) (by simp) (by simp)
    simpa [nullLittleTranslationRotate, Complex.exp_pi_mul_I] using hconst
  intro z
  have hz : z / 2 + z / 2 = z := by ring
  calc
    χ i z = χ i (z / 2) * χ i (z / 2) := by
      rw [← (χ i).map_add_eq_mul, hz]
    _ = χ i (z / 2) * χ i (-(z / 2)) :=
      congrArg (χ i (z / 2) * ·) (hEven _)
    _ = 1 := by rw [← (χ i).map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

end Coelestis.QuantumFieldTheory
