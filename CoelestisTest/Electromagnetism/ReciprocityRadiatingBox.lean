import Coelestis.Electromagnetism.ReciprocityRadiatingBox
import Coelestis.Electromagnetism.SilverMuellerCutoffReciprocity

/-! # EL-45 · Outgoing reciprocity: vector bound and a localized static witness

Witness (W) for `lorentz_reciprocity_of_radiating_boxes`: the static limit `ω = 0` in vacuum
`ε = μ = 1`, with two localized magnetostatic configurations `H₁ = ψ e₁`, `H₂ = ψ e₂`
(`ψ` the smooth radial bump `radialCutoff (1/2)`, equal to `1` at the origin and `0` for
`‖x‖ ≥ 1`), currents `J = ∇ × H`, and `E₁ = E₂ = 0`. The fields are nonzero and compactly
supported, so the scaled outgoing bounds hold for `r ≥ 1` with the decaying envelope
`η r = 1/(1 + r²)` and `Z = 1`, `C = 1`. The electric fields vanish, so the reaction density is
zero pointwise; a witness with nonzero radiating electric fields would need a smooth solution
of the coupled time-harmonic equations and is not attempted here.

Known answers (K): with a longitudinal component `n · E₁ = 1` the reciprocity flux
`E₁ × H₂ - E₂ × H₁` is `(0, -1, 0)`, inside the bound `6 C ε / ‖Z‖ = 6`; for two transverse plane
waves it vanishes; and `H₁` at the origin equals `e₁`.
-/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Matrix MeasureTheory Filter
open scoped Matrix Topology

-- Known answer: a longitudinal component produces the nonzero flux `(0, -1, 0)` within the bound.
example : (![(1 : ℂ), 0, 1] ⨯₃ ![-(1 : ℂ), 0, 0] - ![(0 : ℂ), 1, 0] ⨯₃ ![(0 : ℂ), 1, 0]) =
      ![0, -1, 0] ∧
    ∀ i, ‖(![(1 : ℂ), 0, 1] ⨯₃ ![-(1 : ℂ), 0, 0] -
      ![(0 : ℂ), 1, 0] ⨯₃ ![(0 : ℂ), 1, 0]) i‖ ≤ 6 * 1 * 1 / ‖(1 : ℂ)‖ := by
  refine ⟨?_, fun i => ?_⟩
  · ext j; fin_cases j <;> simp [cross_apply]
  · exact reciprocity_outgoing_vector_bound ![(0 : ℂ), 0, 1]
      ![1, 0, 1] ![0, 1, 0] ![0, 1, 0] ![-1, 0, 0] 1 one_ne_zero 1 1
      zero_le_one zero_le_one
      (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num)
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (fun j => by fin_cases j <;> norm_num [cross_apply, Pi.sub_apply, Pi.smul_apply])
      (fun j => by fin_cases j <;> norm_num [cross_apply, Pi.sub_apply, Pi.smul_apply]) i

-- Known answer: two transverse plane waves with a common admittance have zero flux.
example (i : Fin 3) :
    (![(1 : ℂ), 0, 0] ⨯₃ ![-(1 : ℂ), 0, 0] -
      ![(0 : ℂ), 1, 0] ⨯₃ ![(0 : ℂ), 1, 0]) i = 0 := by
  have h := reciprocity_outgoing_vector_bound ![(0 : ℂ), 0, 1]
    ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![-1, 0, 0] 1 one_ne_zero 1 0
    zero_le_one le_rfl
    (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num)
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (fun j => by fin_cases j <;> norm_num [cross_apply, Pi.sub_apply, Pi.smul_apply])
    (fun j => by fin_cases j <;> norm_num [cross_apply, Pi.sub_apply, Pi.smul_apply]) i
  exact norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The smooth bump `ψ`, complexified. -/
private noncomputable def bumpR (x : R3) : ℂ := ((radialCutoff (1 / 2) x : ℝ) : ℂ)

private lemma bumpR_differentiable : Differentiable ℝ bumpR :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_radialCutoff _)).differentiable one_ne_zero

private lemma bumpR_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : bumpR x = 0 := by
  have hx2 : 2 * (1 / 2 : ℝ) ≤ ‖x‖ := by linarith
  simp only [bumpR]
  rw [radialCutoff_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hx2]
  simp

private noncomputable def bumpH₁ (x : R3) : Fin 3 → ℂ := bumpR x • ![0, 1, 0]
private noncomputable def bumpH₂ (x : R3) : Fin 3 → ℂ := bumpR x • ![0, 0, 1]

private lemma phasorCurl_zero (x : R3) : phasorCurl (fun _ => (0 : Fin 3 → ℂ)) x = 0 := by
  ext j; fin_cases j <;> simp [phasorCurl, phasorPartial]

-- Known answer: the localized field is `e₁` at the origin.
example : bumpH₁ 0 = ![0, 1, 0] := by
  have h : radialCutoff (1 / 2) (0 : R3) = 1 := radialCutoff_eq_one (by norm_num) (by simp)
  simp only [bumpH₁, bumpR, h, Complex.ofReal_one, one_smul]

private lemma eta_tendsto : Tendsto (fun r : ℝ => 1 / (1 + r ^ 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))

-- Witness: two localized static configurations meet every hypothesis.
example :
    (∫ x : R3, (0 : Fin 3 → ℂ) ⬝ᵥ phasorCurl bumpH₁ x -
      (0 : Fin 3 → ℂ) ⬝ᵥ phasorCurl bumpH₂ x) = 0 := by
  refine lorentz_reciprocity_of_radiating_boxes 0 (fun _ => 1) (fun _ => 1)
    (fun _ => 0) bumpH₁ (phasorCurl bumpH₁) (fun _ => 0) bumpH₂ (phasorCurl bumpH₂)
    (fun _ => transpose_one) (fun _ => transpose_one)
    (differentiable_const _) (bumpR_differentiable.smul_const _)
    (differentiable_const _) (bumpR_differentiable.smul_const _)
    (fun x => by rw [phasorCurl_zero]; simp)
    (fun x => by simp)
    (fun x => by rw [phasorCurl_zero]; simp)
    (fun x => by simp)
    (by simp) 1 (fun x _ => by simp) 1 one_ne_zero 1 zero_le_one
    (fun r => 1 / (1 + r ^ 2)) eta_tendsto (fun r => by positivity) ?_
  refine Filter.eventually_atTop.2 ⟨1, fun r hr x hx => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := le_trans hr hx
  have h₁ : bumpH₁ x = 0 := by simp [bumpH₁, bumpR_eq_zero hx1]
  have h₂ : bumpH₂ x = 0 := by simp [bumpH₂, bumpR_eq_zero hx1]
  have hη : 0 ≤ 1 / (1 + r ^ 2) := by positivity
  simp only [h₁, h₂, smul_zero, sub_zero, Pi.zero_apply, norm_zero, dotProduct_zero]
  refine ⟨fun i => ⟨zero_le_one, zero_le_one, ?_, ?_⟩, hη, hη⟩
  · have h0 : ‖(![0, 0, 0] : Fin 3 → ℂ) i‖ = 0 := by fin_cases i <;> simp
    simpa [cross_apply, h0] using hη
  · have h0 : ‖(![0, 0, 0] : Fin 3 → ℂ) i‖ = 0 := by fin_cases i <;> simp
    simpa [cross_apply, h0] using hη

end CoelestisTest.Electromagnetism
