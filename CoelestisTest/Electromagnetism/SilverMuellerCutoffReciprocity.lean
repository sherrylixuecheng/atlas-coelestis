import Coelestis.Electromagnetism.SilverMuellerCutoffReciprocity

/-!
# Tests for EL-46 (Silver–Müller reciprocity by a smooth radial cutoff)

Known answers for the definitions (radial unit vector, shell membership, divergence of a constant
field, the Silver–Müller residual of a field with no magnetic part) and witnesses that the
hypotheses of the cutoff lemma and of the reciprocity theorems can hold together.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix

namespace Coelestis.Electromagnetism.Test

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Known answer: the radial unit vector vanishes at the origin by convention. -/
example : radialUnitC (0 : R3) = 0 := by
  funext i; simp [radialUnitC]

/-- Known answer: the radial unit vector of `2 e₀` is `e₀`. -/
example : radialUnitC (EuclideanSpace.single 0 (2 : ℝ)) = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [radialUnitC]

/-- Known answer: `(3/2) e₀` lies in the unit shell `1 ≤ ‖x‖ ≤ 2`, and the origin does not. -/
example : EuclideanSpace.single 0 (3 / 2 : ℝ) ∈ radialShell 1 ∧ (0 : R3) ∉ radialShell 1 := by
  refine ⟨?_, ?_⟩ <;> simp [radialShell]; norm_num

/-- Known answer: a constant field has zero divergence. -/
example (c : Fin 3 → ℂ) (x : R3) : cutoffDiv (fun _ => c) x = 0 := by
  simp [cutoffDiv, cutoffPartial]

/-- Known answer: with no magnetic field the residual is `a E`. -/
example (a b : ℂ) (E : R3 → Fin 3 → ℂ) (x : R3) :
    silverMuellerResidual a b E (fun _ => 0) x = a • E x := by
  simp [silverMuellerResidual]

/-- Known answer: the exact cancellation with `n = e₀`, `e₁ = e₂ = e₀`, `h₁ = h₂ = e₁` gives `0 = 0`
on both sides (equal field pairs have zero reciprocity flux). -/
example (a b : ℂ) :
    b * (![1, 0, 0] ⬝ᵥ (![1, 0, 0] ⨯₃ ![0, 1, 0] - ![1, 0, 0] ⨯₃ ![0, 1, 0])) =
      ![1, 0, 0] ⬝ᵥ (a • ![1, 0, 0] - b • (![0, 1, 0] ⨯₃ ![1, 0, 0])) -
        ![1, 0, 0] ⬝ᵥ (a • ![1, 0, 0] - b • (![0, 1, 0] ⨯₃ ![1, 0, 0])) :=
  silverMueller_flux_identity a b _ _ _ _ _

/-- Witness: the zero field satisfies every hypothesis of the cutoff lemma. -/
example : ∫ x : R3, cutoffDiv (fun _ => (0 : Fin 3 → ℂ)) x = 0 := by
  refine integral_div_eq_zero_of_shell_flux _ contDiff_const ?_ ?_
  · have : cutoffDiv (fun _ : R3 => (0 : Fin 3 → ℂ)) = 0 := by
      funext x; simp [cutoffDiv, cutoffPartial]
    rw [this]; exact HasCompactSupport.zero
  · simp

/-- Non-vacuous witness for the cutoff lemma: the field `F(x) = χ(‖x‖²) v`, a smooth bump times a
fixed vector, is `C¹`, has compactly supported divergence and vanishes on every shell of radius
`R ≥ 2`, so the lemma applies to it. -/
example (v : Fin 3 → ℂ) :
    ∫ x : R3, cutoffDiv (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) x = 0 := by
  have hφ := contDiff_radialCutoff 1
  have hs := hasCompactSupport_radialCutoff one_pos
  have hφC : ContDiff ℝ 1 (fun x : R3 => ((radialCutoff 1 x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ
  have hsC : HasCompactSupport (fun x : R3 => ((radialCutoff 1 x : ℝ) : ℂ)) :=
    hs.comp_left Complex.ofReal_zero
  apply integral_div_eq_zero_of_shell_flux
  · exact contDiff_pi.2 fun j => hφC.mul contDiff_const
  · have hj : ∀ i : Fin 3, HasCompactSupport (cutoffPartial
        (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) i i) := fun i =>
      (hsC.mul_right (f' := fun _ => v i)).fderiv_apply (𝕜 := ℝ) _
    have : cutoffDiv (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) =
        fun x => cutoffPartial (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) 0 0 x +
          cutoffPartial (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) 1 1 x +
          cutoffPartial (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) 2 2 x := by
      funext x; simp [cutoffDiv, Fin.sum_univ_three]
    rw [this]
    exact ((hj 0).add (hj 1)).add (hj 2)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro x hx
    have hx2 : 2 * 1 ≤ ‖x‖ := by linarith [hx.1]
    simp [radialCutoff_eq_zero one_pos hx2]

/-- Witness: zero fields and sources satisfy all hypotheses of the reciprocity theorem together
(vacuum constants `a = b = 1`). -/
example : ∫ _x : R3, ((0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 := by
  refine lorentz_reciprocity_silver_mueller (1 : ℂ) 1 one_ne_zero (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
    contDiff_const contDiff_const HasCompactSupport.zero HasCompactSupport.zero ?_ ?_ ?_ 0 ?_ ?_
  · intro _x; simp [cutoffDiv, cutoffPartial, reciprocityFluxSM]
  · simp [silverMuellerResidual]
  · simp [silverMuellerResidual]
  · simp
  · simp

/-- Witness: the pointwise Silver–Müller hypothesis with `δ = 0` holds for zero fields. -/
example : ∫ _x : R3, ((0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 := by
  refine lorentz_reciprocity_silver_mueller_pointwise (1 : ℂ) 1 one_ne_zero (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
    contDiff_const contDiff_const HasCompactSupport.zero HasCompactSupport.zero ?_ (fun _ => 0)
    tendsto_const_nhds ?_ ?_ 0 ?_ ?_
  · intro _x; simp [cutoffDiv, cutoffPartial, reciprocityFluxSM]
  · simp [silverMuellerResidual]
  · simp [silverMuellerResidual]
  · simp
  · simp

end Coelestis.Electromagnetism.Test
