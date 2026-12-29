import Coelestis.Response.ClosedShellTDHFGlobalProjectorFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # RS-09 · A gap-two phase flip

For zero two-electron integrals, a two-site equal-weight rank-one
projector rotates under the diagonal gap-two Hamiltonian. Its
lower-left entry has gone from 1/2 to −1/2 at time π/2.
-/

set_option autoImplicit false

open Matrix Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace CoelestisTest.Response

private abbrev Site := Unit ⊕ Unit
private abbrev M := Matrix Site Site ℂ

private def h : M := diagonal (Sum.elim (fun _ => 0) (fun _ => 2))
private def g (_ _ _ _ : Site) : ℝ := 0
private noncomputable def D₀ : M := Matrix.of fun _ _ => 1 / 2

private def upper : M := fromBlocks 0 (Matrix.of fun _ _ => 1) 0 0
private def lower : M := fromBlocks 0 0 (Matrix.of fun _ _ => 1) 0

private noncomputable def phase (z : ℂ) (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * z)

private noncomputable def explicitFlow (t : ℝ) : M :=
  (1 / 2 : ℂ) •
    ((1 : M) + phase (2 * Complex.I) t • upper + phase (-(2 * Complex.I)) t • lower)

private theorem hHermitian : h.IsHermitian := by
  change hᴴ = h
  ext p q
  cases p <;> cases q <;> simp [h, Matrix.conjTranspose_apply]

private theorem densityHermitian : D₀.IsHermitian := by
  change D₀ᴴ = D₀
  ext p q
  simp [D₀, Matrix.conjTranspose_apply]

private theorem densityIdempotent : D₀ * D₀ = D₀ := by
  ext p q
  norm_num [D₀, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem explicitInitial : explicitFlow 0 = D₀ := by
  ext p q
  cases p with
  | inl p =>
    cases p
    cases q with
    | inl q => cases q; simp [explicitFlow, D₀, phase, upper, lower]
    | inr q => cases q; simp [explicitFlow, D₀, phase, upper, lower]
  | inr p =>
    cases p
    cases q with
    | inl q => cases q; simp [explicitFlow, D₀, phase, upper, lower]
    | inr q => cases q; simp [explicitFlow, D₀, phase, upper, lower]

private theorem phase_derivative (z : ℂ) (t : ℝ) :
    HasDerivAt (phase z) (phase z t * z) t := by
  have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t := by
    exact Complex.ofRealCLM.hasDerivAt (x := t)
  have hExp := (hReal.mul_const z).cexp
  change HasDerivAt (phase z) (phase z t * (1 * z)) t at hExp
  rw [one_mul] at hExp
  exact hExp

private theorem explicitDerivative (t : ℝ) :
    HasDerivAt explicitFlow (closedShellTDHFField h g (explicitFlow t)) t := by
  have hF : closedShellFock h (fun p q r s => (g p q r s : ℂ)) (explicitFlow t) = h := by
    ext p q
    simp [closedShellFock, closedShellTwoElectron, g]
  have hCoeff :
      closedShellTDHFField h g (explicitFlow t) =
        (1 / 2 : ℂ) •
          ((0 : M) + (phase (2 * Complex.I) t * (2 * Complex.I)) • upper +
            (phase (-(2 * Complex.I)) t * (-(2 * Complex.I))) • lower) := by
    unfold closedShellTDHFField
    rw [hF]
    ext p q
    cases p with
    | inl p =>
      cases p
      cases q with
      | inl q => cases q; simp [explicitFlow, h, upper, lower, diagonal_mul, mul_diagonal]
      | inr q => cases q; simp [explicitFlow, h, upper, lower, diagonal_mul, mul_diagonal]; ring
    | inr p =>
      cases p
      cases q with
      | inl q => cases q; simp [explicitFlow, h, upper, lower, diagonal_mul, mul_diagonal]; ring
      | inr q => cases q; simp [explicitFlow, h, upper, lower, diagonal_mul, mul_diagonal]
  rw [hCoeff]
  exact (((hasDerivAt_const t (1 : M)).fun_add
    ((phase_derivative (2 * Complex.I) t).smul_const upper)).fun_add
    ((phase_derivative (-(2 * Complex.I)) t).smul_const lower)).const_smul (1 / 2 : ℂ)

private theorem explicitPhaseFlip :
    explicitFlow (Real.pi / 2) (Sum.inr ()) (Sum.inl ()) = -(1 / 2 : ℂ) := by
  have hPhase : phase (-(2 * Complex.I)) (Real.pi / 2) = -1 := by
    unfold phase
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    have hArg : ((Real.pi : ℂ) / 2) * -(2 * Complex.I) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [hArg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  simp [explicitFlow, upper, lower, hPhase]

example :
    ∃ D : ℝ → M, D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField h g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀) ∧
      D (Real.pi / 2) (Sum.inr ()) (Sum.inl ()) = -(1 / 2 : ℂ) := by
  have hERI : IsRealERI g := fun _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨D, hStart, hFlow, hUnique⟩ :=
    closedShellTDHF_global_projector_flow h g D₀ hHermitian hERI densityHermitian densityIdempotent
  refine ⟨D, hStart, fun t =>
    ⟨(hFlow t).1, (hFlow t).2.1, (hFlow t).2.2.1, (hFlow t).2.2.2.1⟩, ?_⟩
  rw [← hUnique explicitFlow explicitInitial explicitDerivative]
  exact explicitPhaseFlip

end CoelestisTest.Response
