import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Coelestis.QuantumFoundations.VirialLine

/-! # Virial theorem on the line: harmonic-oscillator witness (QM-05.8, QM-05.10)

The ground state `ψ(x) = e^{−x²/2}` of `−½ ψ'' + (x²/2) ψ = ½ ψ` (`c = ½`, `E = ½`) satisfies all
hypotheses of `virial_line` and `virial_line_homogeneous` (`k = 2`). Known answer: its boundary
function `B` vanishes identically. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations

open MeasureTheory Coelestis.QuantumFoundations

private noncomputable def ψ₀ (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)
private noncomputable def ψ₀' (x : ℝ) : ℝ := -x * Real.exp (-x ^ 2 / 2)
private noncomputable def ψ₀'' (x : ℝ) : ℝ := (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)
private noncomputable def V₀ (x : ℝ) : ℝ := x ^ 2 / 2

private theorem hψ₀ (x : ℝ) : HasDerivAt ψ₀ (ψ₀' x) x := by
  have h := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg.div_const 2).exp
  have hf : ψ₀ = fun y => Real.exp (-(y * y) / 2) := by
    funext y
    unfold ψ₀
    rw [sq]
  have hd : ψ₀' x = Real.exp (-(x * x) / 2) * (-(1 * x + x * 1) / 2) := by
    unfold ψ₀'
    rw [sq]
    ring
  rw [hf, hd]
  exact h

private theorem hψ₀' (x : ℝ) : HasDerivAt ψ₀' (ψ₀'' x) x := by
  have h := (hasDerivAt_id' x).neg.mul (hψ₀ x)
  have hf : ψ₀' = fun y => -y * ψ₀ y := by
    funext y
    rfl
  have hd : ψ₀'' x = -1 * ψ₀ x + -x * ψ₀' x := by
    unfold ψ₀'' ψ₀' ψ₀
    ring
  rw [hf, hd]
  exact h

private theorem hV₀ (x : ℝ) : HasDerivAt V₀ x x := by
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
  have hf : V₀ = fun y => y * y / 2 := by
    funext y
    unfold V₀
    ring
  rw [hf]
  convert h using 1
  ring

private theorem hEig₀ (x : ℝ) : -(1 / 2 : ℝ) * ψ₀'' x + V₀ x * ψ₀ x = (1 / 2 : ℝ) * ψ₀ x := by
  unfold ψ₀'' V₀ ψ₀
  ring

private theorem exp_sq (x : ℝ) : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-1 * x ^ 2) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem hx2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-1 * x ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)

/-- Known answer: the boundary function of the harmonic ground state vanishes identically. -/
theorem boundary_zero (x : ℝ) :
    x * ((1 / 2 : ℝ) * ψ₀' x ^ 2 - (V₀ x - 1 / 2) * ψ₀ x ^ 2) +
      (1 / 2 : ℝ) * (ψ₀ x * ψ₀' x) = 0 := by
  unfold ψ₀ ψ₀' V₀
  ring

private theorem hKin₀ : Integrable fun x => ψ₀' x ^ 2 := by
  refine hx2.congr (Filter.Eventually.of_forall fun x => ?_)
  show x ^ 2 * Real.exp (-1 * x ^ 2) = ψ₀' x ^ 2
  unfold ψ₀'
  rw [mul_pow, neg_sq, exp_sq]

private theorem hVir₀ : Integrable fun x => x * x * ψ₀ x ^ 2 := by
  refine hx2.congr (Filter.Eventually.of_forall fun x => ?_)
  show x ^ 2 * Real.exp (-1 * x ^ 2) = x * x * ψ₀ x ^ 2
  unfold ψ₀
  rw [exp_sq]
  ring

private theorem hBdry₀ : Integrable fun x =>
    x * ((1 / 2 : ℝ) * ψ₀' x ^ 2 - (V₀ x - 1 / 2) * ψ₀ x ^ 2) +
      (1 / 2 : ℝ) * (ψ₀ x * ψ₀' x) := by
  have h : (fun x => x * ((1 / 2 : ℝ) * ψ₀' x ^ 2 - (V₀ x - 1 / 2) * ψ₀ x ^ 2) +
      (1 / 2 : ℝ) * (ψ₀ x * ψ₀' x)) = fun _ => (0 : ℝ) := funext boundary_zero
  rw [h]
  exact integrable_zero _ _ _

/-- Witness: all hypotheses of `virial_line_homogeneous` hold together for the harmonic ground
state with `k = 2`, giving `⟨T⟩ = ⟨V⟩`. -/
example : 2 * ((1 / 2 : ℝ) * ∫ x, ψ₀' x ^ 2) = 2 * ∫ x, V₀ x * ψ₀ x ^ 2 :=
  virial_line_homogeneous (1 / 2) (1 / 2) 2 ψ₀ ψ₀' ψ₀'' V₀ id hψ₀ hψ₀' hV₀ hEig₀
    (fun x => by show x * x = 2 * (x ^ 2 / 2); ring) hKin₀ hVir₀ hBdry₀

end CoelestisTest.QuantumFoundations
