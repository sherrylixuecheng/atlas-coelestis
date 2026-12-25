import Coelestis.Electromagnetism.OutgoingGreenDecay

/-!
# Tests for EL-45 · outgoing Green representation and magnetic bounds

* `outgoingGreenPotential` against a Dirac source at the origin of `ℝ³` with unit weight on
  the unit ball: the value at `x = 2 e₀`, `k = 1` is `e^{2i}/2` (known answer), and the
  scaled bound `‖x‖ ‖u(x)‖ = 1 ≤ 2 ‖J‖₁ = 2` is an instance of `outgoingGreen_scaled_bound`.
* `magnetic_bound_of_outgoing_residual` for an exact outgoing plane wave.
* `reciprocity_source_eq_zero_of_outgoing_electric` for two distinct outgoing plane waves.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix
open scoped Topology

namespace Coelestis.Electromagnetism.OutgoingGreenDecayTest

open Coelestis.Electromagnetism

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def Jball : E3 → ℂ := (Metric.closedBall (0 : E3) 1).indicator (fun _ => 1)

private noncomputable def x2 : E3 := EuclideanSpace.single 0 2

private lemma x2_norm : ‖x2‖ = 2 := by simp [x2]

private lemma Jball_int : Integrable Jball (Measure.dirac (0 : E3)) :=
  (integrable_const (1 : ℂ)).indicator measurableSet_closedBall

private lemma Jball_supp : ∀ y : E3, 1 < ‖y‖ → Jball y = 0 := by
  intro y hy
  simp [Jball, Set.indicator, Metric.mem_closedBall, not_le.mpr hy]

/-- **Known answer.** With a Dirac source at the origin the potential is `e^{ik|x|}/|x|`. -/
private lemma pot_val : outgoingGreenPotential (Measure.dirac (0 : E3)) 1 Jball x2 =
    Complex.exp (2 * Complex.I) / 2 := by
  rw [outgoingGreenPotential, integral_dirac]
  simp [Jball, x2_norm]

private lemma L1 : ∫ y, ‖Jball y‖ ∂(Measure.dirac (0 : E3)) = 1 := by
  rw [integral_dirac]; simp [Jball]

/-- **Witness.** `outgoingGreen_scaled_bound` for the Dirac source at the origin, unit source radius,
`k = 1`, at `‖x‖ = 2`. With `‖potential‖ = 1/2` the left side is exactly `1`. -/
example : ‖x2‖ * ‖outgoingGreenPotential (Measure.dirac (0 : E3)) 1 Jball x2‖ ≤ 2 * 1 := by
  have h := outgoingGreen_scaled_bound (Measure.dirac (0 : E3)) 1 Jball x2 1 Jball_int Jball_supp
    (by rw [x2_norm]; norm_num) (by rw [x2_norm]; norm_num)
  rwa [L1] at h

private lemma pot_norm : ‖outgoingGreenPotential (Measure.dirac (0 : E3)) 1 Jball x2‖ = 1 / 2 := by
  rw [pot_val, norm_div, show (2 : ℂ) * Complex.I = ((2 : ℝ) : ℂ) * Complex.I by norm_num,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

private def nz : Fin 3 → ℂ := ![0, 0, 1]
private def Ea : Fin 3 → ℂ := ![1, 0, 0]
private def Ha : Fin 3 → ℂ := ![0, 1, 0]
private def Eb : Fin 3 → ℂ := ![0, 1, 0]
private def Hb : Fin 3 → ℂ := ![-1, 0, 0]

private lemma resA : nz ⨯₃ Ea - (1 : ℂ) • Ha = 0 := by
  ext j; fin_cases j <;> simp [nz, Ea, Ha, cross_apply]
private lemma resB : nz ⨯₃ Eb - (1 : ℂ) • Hb = 0 := by
  ext j; fin_cases j <;> simp [nz, Eb, Hb, cross_apply]

/-- **Witness.** Two exactly outgoing plane-wave fields on a one-point sphere (`n = e_z`,
`E₁ = e_x`, `H₁ = e_y`, `E₂ = e_y`, `H₂ = −e_x`, `Z = 1`) with residual bound `ε(r) = 1/r`;
the reciprocity theorem forces their boundary flux to vanish. -/
example : ∫ _s : Unit, nz ⬝ᵥ (Ea ⨯₃ Hb - Eb ⨯₃ Ha) ∂(Measure.dirac ()) = 0 := by
  refine reciprocity_source_eq_zero_of_outgoing_electric (Measure.dirac ()) (fun _ => nz)
    (fun _ _ => Ea) (fun _ _ => Eb) (fun _ _ => Ha) (fun _ _ => Hb) 1 1 (fun r => r⁻¹) _
    one_ne_zero ?_ tendsto_inv_atTop_zero ?_ (Eventually.of_forall fun _ => rfl)
  · intro s j; fin_cases j <;> simp [nz]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr s j
    rw [resA, resB]
    refine ⟨?_, ?_, ?_, ?_⟩
    · fin_cases j <;> simp [Ea]
    · fin_cases j <;> simp [Eb]
    · simpa using (inv_pos.mpr hr).le
    · simpa using (inv_pos.mpr hr).le

/-- **Witness.** The magnetic bound for an exact outgoing plane wave `n = e_z`, `E = e_x`,
`H = e_y`, `Z = 1`, `C_E = 1`, `ε = 0`. -/
example :
    ‖(![(0 : ℂ), 1, 0] : Fin 3 → ℂ) (1 : Fin 3)‖ ≤ (2 * 1 + 0) / ‖(1 : ℂ)‖ := by
  apply magnetic_bound_of_outgoing_residual
    ![(0 : ℂ), 0, 1] ![(1 : ℂ), 0, 0] _ 1 1 0 (by norm_num)
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp [cross_apply, Pi.smul_apply, Pi.sub_apply]

end Coelestis.Electromagnetism.OutgoingGreenDecayTest
