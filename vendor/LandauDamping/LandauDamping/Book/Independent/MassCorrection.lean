import LandauDamping.Book.Independent.Statement

/-!
# Algebraic correction of total source mass

An arbitrary integrable unit-mass profile removes the total mass of a source.  All integrals use
the exact iterated box--velocity convention of `HasZeroTotalMass`.
-/

namespace LandauDamping.IndepMV

open MeasureTheory

noncomputable section

variable {d : ℕ}

/-- The total source integral, with the same order and fundamental box as `HasZeroTotalMass`. -/
def sourceTotalMass
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin d),
    ∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v

/-- Integrability exactly sufficient for the iterated source total mass. -/
def SourceMassIntegrable
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ v, IntegrableOn (fun x => u x v)
    (Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi))) ∧
  Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
    ∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v)

/-- Subtract the total mass times a fixed unit-mass profile. -/
def massCorrect
    (u g : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  u x v - sourceTotalMass u * g x v

theorem sourceTotalMass_eq_zero_iff (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    HasZeroTotalMass u ↔ sourceTotalMass u = 0 := Iff.rfl

theorem sourceMassIntegrable_massCorrect {u g :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : SourceMassIntegrable u) (hg : SourceMassIntegrable g) :
    SourceMassIntegrable (massCorrect u g) := by
  refine ⟨fun v => (hu.1 v).sub ((hg.1 v).const_mul (sourceTotalMass u)), ?_⟩
  have heq : (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi),
        massCorrect u g x v) = fun v =>
      (∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v) -
        sourceTotalMass u *
          (∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), g x v) := by
    funext v
    simp only [massCorrect]
    rw [integral_sub (hu.1 v) ((hg.1 v).const_mul _)]
    change _ - ∫ x in _, sourceTotalMass u • g x v = _
    rw [integral_smul]
    simp only [smul_eq_mul]
  rw [heq]
  exact hu.2.sub (hg.2.const_mul (sourceTotalMass u))

theorem hasZeroTotalMass_massCorrect {u g :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : SourceMassIntegrable u) (hg : SourceMassIntegrable g)
    (hunit : sourceTotalMass g = 1) :
    HasZeroTotalMass (massCorrect u g) := by
  rw [sourceTotalMass_eq_zero_iff]
  rw [sourceTotalMass]
  simp only [massCorrect]
  simp_rw [integral_sub (hu.1 _) ((hg.1 _).const_mul _)]
  simp_rw [show ∀ v x, sourceTotalMass u * g x v = sourceTotalMass u • g x v by simp]
  simp_rw [integral_smul]
  simp only [smul_eq_mul]
  rw [integral_sub hu.2 (hg.2.const_mul _)]
  change _ - ∫ v, sourceTotalMass u •
    (∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), g x v) = 0
  rw [integral_smul]
  simp only [smul_eq_mul]
  change sourceTotalMass u - sourceTotalMass u * sourceTotalMass g = 0
  rw [hunit, mul_one, sub_self]

theorem periodic_massCorrect {u g :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Periodic2Pi u) (hg : Periodic2Pi g) : Periodic2Pi (massCorrect u g) := by
  intro i x v
  simp only [massCorrect, hu i x v, hg i x v]

theorem real_massCorrect {u g :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ∀ x v, star (u x v) = u x v) (hg : ∀ x v, star (g x v) = g x v)
    (hM : star (sourceTotalMass u) = sourceTotalMass u) :
    ∀ x v, star (massCorrect u g x v) = massCorrect u g x v := by
  intro x v
  simp [massCorrect, hu, hg, hM]

end

end LandauDamping.IndepMV
