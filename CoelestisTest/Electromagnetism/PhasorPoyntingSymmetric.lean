import Coelestis.Electromagnetism.PhasorPoyntingSymmetric

/-!
# Checks of the symmetric-medium phasor Poynting balance (EL-68, scoped result for EL-45)

Known answer: the oriented cross product of `x̂` and `ŷ` has unit `z` component.

Non-vacuity: in the medium `ε = μ = 1` at `ω = 1`, the uniform field `E = x̂`,
`H = 0` with the reactive current `J = i x̂` satisfies both phasor Maxwell
equations. The balance then says the real Poynting divergence equals
`−Re(E · J̄) = −Re(−i) = 0`: a current in quadrature with the field does no
time-averaged work.
-/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Matrix

local notation "R3" => EuclideanSpace ℝ (Fin 3)

example (x : R3) :
    phasorPoynting (fun _ => ![1, 0, 0]) (fun _ => ![0, 1, 0]) x 2 = 1 := by
  norm_num [phasorPoynting, cross_apply]

/-- Known answer: the source work of the reactive current is zero. -/
example : -((![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ fun j => star ((![Complex.I, 0, 0] : Fin 3 → ℂ) j)).re
    = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The balance applied to the uniform field driven by a reactive current. -/
example (x : R3) :
    (phasorDiv (phasorPoynting (fun _ => (![1, 0, 0] : Fin 3 → ℂ)) (fun _ => 0)) x).re = 0 := by
  have hE0 : phasorCurl (fun _ : R3 => (![1, 0, 0] : Fin 3 → ℂ)) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  have hH0 : phasorCurl (fun _ : R3 => (0 : Fin 3 → ℂ)) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  have hJ : (![Complex.I, 0, 0] : Fin 3 → ℂ) =
      (Complex.I * ((1 : ℝ) : ℂ)) •
        ((1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *ᵥ (![1, 0, 0] : Fin 3 → ℂ)) := by
    ext j
    fin_cases j <;> simp
  rw [phasor_poynting_symmetric_source_balance 1 1 1 (fun _ => ![1, 0, 0]) (fun _ => 0)
    (fun _ => ![Complex.I, 0, 0]) x (by simp) (by simp)
    (differentiableAt_const _) (differentiableAt_const _)
    (by rw [hE0]; simp)
    (by rw [hH0, hJ]; ext j; fin_cases j <;> simp)]
  simp [dotProduct, Fin.sum_univ_three]


private lemma fderiv_coordC (j : Fin 3) (x v : R3) :
    fderiv ℝ (fun y : R3 => ((y j : ℝ) : ℂ)) x v = ((v j : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y : R3 => ((y j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) x :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma curl_constC (A : Fin 3 → ℂ) (x : R3) : phasorCurl (fun _ => A) x = 0 := by
  ext j
  fin_cases j <;> simp [phasorCurl, phasorPartial]

/-- The magnetic field `H = x₁ e₂`. -/
private noncomputable def loopH (x : R3) : Fin 3 → ℂ := ![0, 0, ((x 1 : ℝ) : ℂ)]

private lemma differentiable_loopH : Differentiable ℝ loopH := by
  rw [differentiable_pi]
  intro j
  fin_cases j
  · simp [loopH]
  · simp [loopH]
  · simp only [loopH]
    exact (Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ)).differentiable

/-- Known answer: `∇ × (x₁ e₂) = e₀`. -/
private lemma curl_loopH (x : R3) : phasorCurl loopH x = ![1, 0, 0] := by
  ext j
  fin_cases j <;> simp [phasorCurl, phasorPartial, loopH, fderiv_coordC]

/-- The unit box `[0, 1]³` lies in the closed ball of radius `2`. -/
private lemma unitBox_subset :
    Set.Icc (0 : R3) (WithLp.toLp 2 (fun _ => (1 : ℝ))) ⊆ Metric.closedBall 0 2 := by
  intro x hx
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => ⟨by simpa using hx.1 i, by simpa using hx.2 i⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [h0 0, h0 1, h0 2]

private lemma unitBox_le : (0 : R3) ≤ WithLp.toLp 2 (fun _ => (1 : ℝ)) := fun i => by simp

/-! ### A non-degenerate witness with non-zero source work

Static limit `ω = 0`, `ε = μ = 1`: the uniform field `E = e₀` together with the magnetic field
`H = x₁ e₂`, whose curl is the current `J = e₀` in phase with `E`. The source work density
`−Re(E · J̄) = −1` is non-zero; the Poynting vector `E × H̄ = −x₁ e₁` has divergence `−1`. On the
unit box the outward flux vanishes on the face `x₁ = 0` and equals `−1` on the face `x₁ = 1`, so
the box balance returns the known answer `−1`. -/

/-- Known answer from the pointwise balance: the real Poynting divergence is `−1`. -/
example (x : R3) :
    (phasorDiv (phasorPoynting (fun _ => (![1, 0, 0] : Fin 3 → ℂ)) loopH) x).re = -1 := by
  rw [phasor_poynting_symmetric_source_balance 0 1 1 (fun _ => ![1, 0, 0]) loopH
    (fun _ => ![1, 0, 0]) x (by simp) (by simp)
    (differentiableAt_const _) (differentiable_loopH x) (by simp [curl_constC])
    (by rw [curl_loopH]; simp)]
  simp [dotProduct, Fin.sum_univ_three]

/-- Known answer from the box balance in symmetric tensor form: the source work over the unit
box is `−1`, read off from the face `x₁ = 1`. -/
example :
    (∫ _x in Set.Icc (0 : R3) (WithLp.toLp 2 (fun _ => (1 : ℝ))),
      -((![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ (fun j => star ((![1, 0, 0] : Fin 3 → ℂ) j))).re) = -1 := by
  have h := phasor_poynting_symmetric_box_balance 0 (fun _ => 1) (fun _ => 1)
    (fun _ => ![1, 0, 0]) loopH (fun _ => ![1, 0, 0]) _ _ unitBox_le
    (fun _ => by simp) (fun _ => by simp) (differentiable_const _) differentiable_loopH
    (fun x => by simp [curl_constC]) (fun x => by rw [curl_loopH]; simp)
    ((MeasureTheory.integrableOn_const
      (C := -((![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ (fun j => star ((![1, 0, 0] : Fin 3 → ℂ) j))).re)
      (MeasureTheory.measure_closedBall_lt_top (x := (0 : R3)) (r := 2)).ne).mono_set unitBox_subset)
  rw [h, Fin.sum_univ_three]
  simp [phasorPoynting, loopH, cross_apply]
  rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal (a := fun _ => (0 : ℝ))
    (b := fun _ => 1) (fun _ => zero_le_one)]
  simp

end CoelestisTest.Electromagnetism
