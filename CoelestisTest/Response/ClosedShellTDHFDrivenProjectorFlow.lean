import Coelestis.Response.ClosedShellTDHFDrivenProjectorFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # RS-09 · Driven phase flip

The one-body gap grows as 2πt. With zero ERIs and the initial
equal-weight projector, the lower-left phase is exp(−iπt²), so the
actual all-time solution has lower-left entry −1/2 at t=1.
-/

set_option autoImplicit false

open Matrix Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace CoelestisTest.Response

private abbrev Site := Unit ⊕ Unit
private abbrev M := Matrix Site Site ℂ

private noncomputable def H : M :=
  diagonal (Sum.elim (fun _ => 0) (fun _ => (2 : ℂ) * Real.pi))

private noncomputable def h (t : ℝ) : M := t • H
private def g (_ _ _ _ : Site) : ℝ := 0
private noncomputable def D₀ : M := Matrix.of fun _ _ => 1 / 2

private def upper : M := fromBlocks 0 (Matrix.of fun _ _ => 1) 0 0
private def lower : M := fromBlocks 0 0 (Matrix.of fun _ _ => 1) 0
private noncomputable def z : ℂ := Real.pi * Complex.I
private noncomputable def phase (w : ℂ) (t : ℝ) : ℂ := Complex.exp ((t : ℂ) ^ 2 * w)

private noncomputable def explicitFlow (t : ℝ) : M :=
  (1 / 2 : ℂ) • ((1 : M) + phase z t • upper + phase (-z) t • lower)

private theorem hContinuous : Continuous h := continuous_id.smul continuous_const

private theorem hDiagonal (t : ℝ) :
    h t = diagonal (Sum.elim (fun _ => 0) (fun _ => (t : ℂ) * (2 * Real.pi))) := by
  ext p q
  by_cases hpq : p = q
  · subst q
    cases p <;> simp [h, H, Matrix.diagonal_apply, Algebra.smul_def]
  · simp [h, H, Matrix.diagonal_apply, hpq]

private theorem hHermitian (t : ℝ) : (h t).IsHermitian := by
  change (h t)ᴴ = h t
  rw [hDiagonal]
  ext p q
  cases p <;> cases q <;> simp [Matrix.conjTranspose_apply]

private theorem densityHermitian : D₀.IsHermitian := by
  change D₀ᴴ = D₀
  ext p q
  simp [D₀, Matrix.conjTranspose_apply]

private theorem densityIdempotent : D₀ * D₀ = D₀ := by
  ext p q
  norm_num [D₀, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem explicitInitial : explicitFlow 0 = D₀ := by
  ext p q
  rcases p with p | p <;> cases p <;> rcases q with q | q <;> cases q <;>
    simp [explicitFlow, D₀, phase, upper, lower]

private theorem phase_derivative (w : ℂ) (t : ℝ) :
    HasDerivAt (phase w) (phase w t * (2 * (t : ℂ) * w)) t := by
  have hReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt (x := t)
  have hp := ((hReal.pow 2).mul_const w).cexp
  change HasDerivAt (phase w)
    (phase w t * ((2 : ℂ) * (t : ℂ) ^ (2 - 1) * 1 * w)) t at hp
  have hCoeff : (2 : ℂ) * (t : ℂ) ^ (2 - 1) * 1 * w = 2 * (t : ℂ) * w := by
    norm_num
  rw [hCoeff] at hp
  exact hp

private theorem explicitDerivative (t : ℝ) :
    HasDerivAt explicitFlow (closedShellTDHFField (h t) g (explicitFlow t)) t := by
  have hF : closedShellFock (h t) (fun p q r s => (g p q r s : ℂ)) (explicitFlow t) = h t := by
    ext p q
    simp [closedShellFock, closedShellTwoElectron, g]
  have hCoeff :
      closedShellTDHFField (h t) g (explicitFlow t) =
        (1 / 2 : ℂ) • ((0 : M) + (phase z t * (2 * (t : ℂ) * z)) • upper +
          (phase (-z) t * (2 * (t : ℂ) * (-z))) • lower) := by
    unfold closedShellTDHFField
    rw [hF, hDiagonal]
    ext p q
    rcases p with p | p <;> cases p <;> rcases q with q | q <;> cases q <;>
      simp [explicitFlow, upper, lower, diagonal_mul, mul_diagonal, z] <;> ring
  rw [hCoeff]
  exact (((hasDerivAt_const t (1 : M)).fun_add
    ((phase_derivative z t).smul_const upper)).fun_add
    ((phase_derivative (-z) t).smul_const lower)).const_smul (1 / 2 : ℂ)

private theorem explicitPhaseFlip :
    explicitFlow 1 (Sum.inr ()) (Sum.inl ()) = -(1 / 2 : ℂ) := by
  have hp : phase (-z) 1 = -1 := by
    unfold phase z
    rw [Complex.ofReal_one, one_pow, one_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  simp [explicitFlow, upper, lower, hp]

example :
    ∃ D : ℝ → M, D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀) ∧
      D 1 (Sum.inr ()) (Sum.inl ()) = -(1 / 2 : ℂ) := by
  have hERI : IsRealERI g := fun _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨D, hStart, hFlow, hUnique⟩ :=
    closedShellTDHF_driven_projector_flow h g D₀ hContinuous hHermitian hERI
      densityHermitian densityIdempotent
  refine ⟨D, hStart, fun t =>
    ⟨(hFlow t).1, (hFlow t).2.1, (hFlow t).2.2.1, (hFlow t).2.2.2.1⟩, ?_⟩
  rw [← hUnique explicitFlow explicitInitial explicitDerivative]
  exact explicitPhaseFlip

end CoelestisTest.Response
