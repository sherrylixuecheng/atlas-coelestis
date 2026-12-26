import Coelestis.Electromagnetism.BiotSavartNonzeroCurrent

/-! # EL-17 · Tests for the non-zero current witness

Non-vacuity of `magnetostatic_maxwell` with a non-zero current: the witness hypotheses feed the
theorem directly. Known answer: for `μ₀ = 1` the resulting `∇ × (∇ × A)` is the non-zero current
itself, so the magnetostatic field of the witness has non-vanishing curl. -/

set_option autoImplicit false

open Coelestis.Electromagnetism Space

/-- Non-vacuity: `magnetostatic_maxwell` applies to a non-zero current, for every `μ₀`. -/
example (μ₀ : ℝ) : ∃ (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3)), J ≠ 0 ∧
    (∇ ⬝ (∇ ⨯ magnetostaticPotential μ₀ K J)) = 0 ∧
      (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) = fun x => μ₀ • J x := by
  obtain ⟨K, J, -, -, hSupp, hJ, -, hA, hG, hP⟩ :=
    exists_nonzero_current_magnetostatic_hypotheses μ₀
  exact ⟨K, J, hJ, magnetostatic_maxwell μ₀ K J hSupp hA hG hP⟩

/-- Known answer: at `μ₀ = 1` the curl of the magnetic field of the witness is not identically
zero (it equals the non-zero current). -/
example : ∃ (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3)),
    (∇ ⨯ (∇ ⨯ magnetostaticPotential 1 K J)) = J ∧ (∇ ⨯ (∇ ⨯ magnetostaticPotential 1 K J)) ≠ 0 := by
  obtain ⟨K, J, -, -, hSupp, hJ, -, hA, hG, hP⟩ :=
    exists_nonzero_current_magnetostatic_hypotheses 1
  have hCurl : (∇ ⨯ (∇ ⨯ magnetostaticPotential 1 K J)) = J := by
    rw [(magnetostatic_maxwell 1 K J hSupp hA hG hP).2]
    funext x
    exact one_smul ℝ (J x)
  exact ⟨K, J, hCurl, by rw [hCurl]; exact hJ⟩
