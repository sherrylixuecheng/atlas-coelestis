import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# QI-06 · Power-law Ising couplings violate uniform exponential tails and linear cones

Two sites at distance `r` with Hamiltonian `r^(-α) Z ⊗ Z`. The commutator of the evolved `X ⊗ 1`
with `1 ⊗ X` has the matrix entry `2 i sin (2 r^(-α) t)` between `|00⟩` and `|11⟩`. An entry is a
lower bound for the operator norm, so a lower bound on it refutes upper bounds on the commutator.
In the commuting `N`-site Ising model the remaining couplings only multiply this commutator by a
unitary, so the same entry size appears there; that reduction is in the accompanying note.

Results: no constants `C, v` and rate `μ > 0` independent of `r` give `C exp (v t - μ r)`; and for
`α = 1/2` no linear light cone exists. The finite-range theorem of QI-06 is not contradicted: its
constants depend on the interaction diameter.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix Filter
open scoped Kronecker Topology

/-- Eigenvalue `1` or `-1` of `Z`. -/
def isingSign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

/-- The coupling matrix `Z ⊗ Z`. -/
noncomputable def isingZZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal fun s => ((isingSign s.1 * isingSign s.2 : ℝ) : ℂ)

/-- The evolution `exp (i θ Z ⊗ Z)`, where `θ` is coupling times time. -/
noncomputable def isingPropagator (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • isingZZ)

/-- The bit flip `X`. -/
noncomputable def isingFlip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The commutator of the evolved `X ⊗ 1` with `1 ⊗ X`. -/
noncomputable def isingCommutator (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let A := isingPropagator θ * (isingFlip ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * isingPropagator (-θ)
  let B := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ isingFlip
  A * B - B * A

/-- The power-law coupling `r^(-α)`. -/
noncomputable def powerCoupling (α : ℝ) (r : ℕ) : ℝ := (r : ℝ) ^ (-α)

private lemma isingPropagator_eq (θ : ℝ) : isingPropagator θ =
    diagonal fun s => Complex.exp
      (Complex.I * (θ : ℂ) * ((isingSign s.1 * isingSign s.2 : ℝ) : ℂ)) := by
  have hSmul : (Complex.I * (θ : ℂ)) • isingZZ = diagonal fun s : Fin 2 × Fin 2 =>
      Complex.I * (θ : ℂ) * ((isingSign s.1 * isingSign s.2 : ℝ) : ℂ) := by
    unfold isingZZ
    ext s s'
    by_cases h : s = s' <;> simp [h]
  unfold isingPropagator
  rw [hSmul, Matrix.exp_diagonal]
  congr 1
  ext s
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- The exact corner entry of the commutator. -/
theorem isingCommutator_corner (θ : ℝ) :
    isingCommutator θ (0, 0) (1, 1) = 2 * Complex.I * (Real.sin (2 * θ) : ℂ) := by
  have hEntry : isingCommutator θ (0, 0) (1, 1) =
      Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ) -
        Complex.exp (-(Complex.I * θ)) * Complex.exp (-(Complex.I * θ)) := by
    simp only [isingCommutator, isingPropagator_eq, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      isingFlip, Matrix.one_apply, isingSign]
    simp
  rw [hEntry, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_sin, Complex.sin]
  have hPlus : Complex.I * (θ : ℂ) + Complex.I * θ = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hMinus : -(Complex.I * (θ : ℂ)) + -(Complex.I * θ) = -((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hPlus, hMinus]
  linear_combination (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) -
    Complex.exp (-((2 * θ : ℝ) : ℂ) * Complex.I)) * Complex.I_mul_I

/-- The size of the corner entry. -/
theorem norm_isingCommutator_corner (θ : ℝ) :
    ‖isingCommutator θ (0, 0) (1, 1)‖ = 2 * |Real.sin (2 * θ)| := by
  rw [isingCommutator_corner, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_two, mul_one]

/-- No distance-independent exponential tail bound holds for a power law of positive integer
exponent. -/
theorem no_uniform_exponential_tail (α : ℕ) (hα : 1 ≤ α) :
    ¬ ∃ C v μ : ℝ, 0 < μ ∧ ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ, 0 ≤ t →
      ‖isingCommutator (powerCoupling α r * t) (0, 0) (1, 1)‖ ≤
        C * Real.exp (v * t - μ * r) := by
  rintro ⟨C, v, μ, hμ, hBound⟩
  have hLower : ∀ r : ℕ, 2 ≤ r →
      2 * μ ^ α ≤ C * Real.exp v * ((μ * r) ^ α * Real.exp (-(μ * r))) := by
    intro r hr
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hrPos : (0 : ℝ) < r := by linarith
    have hPow : (r : ℝ) ≤ (r : ℝ) ^ α := le_self_pow₀ (by linarith) (by omega)
    have hPowPos : (0 : ℝ) < (r : ℝ) ^ α := pow_pos hrPos α
    have hCoupling : powerCoupling α r = ((r : ℝ) ^ α)⁻¹ := by
      rw [powerCoupling, Real.rpow_neg hrPos.le, Real.rpow_natCast]
    set θ : ℝ := ((r : ℝ) ^ α)⁻¹ with hθ
    have hθPos : 0 < θ := inv_pos.mpr hPowPos
    have hθHalf : θ ≤ 1 / 2 := by
      rw [hθ, ← one_div]
      exact one_div_le_one_div_of_le two_pos (hrR.trans hPow)
    have hSin : θ ≤ |Real.sin (2 * θ)| := by
      have hArg : |2 * θ| ≤ Real.pi / 2 := by
        rw [abs_of_pos (by positivity)]
        linarith [Real.pi_gt_three]
      have h := Real.mul_abs_le_abs_sin hArg
      rw [abs_of_pos (by positivity : 0 < 2 * θ)] at h
      refine le_trans ?_ h
      have hPi : (1 : ℝ) ≤ 2 / Real.pi * 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        linarith [Real.pi_le_four]
      calc θ = 1 * θ := (one_mul θ).symm
        _ ≤ 2 / Real.pi * 2 * θ := mul_le_mul_of_nonneg_right hPi hθPos.le
        _ = 2 / Real.pi * (2 * θ) := by ring
    have h := hBound r (by omega) 1 zero_le_one
    rw [hCoupling, mul_one, mul_one, norm_isingCommutator_corner] at h
    have hMain : 2 * θ ≤ C * Real.exp (v - μ * r) := le_trans (by linarith) h
    have hScaled := mul_le_mul_of_nonneg_right hMain (pow_pos (mul_pos hμ hrPos) α).le
    have hLeft : 2 * θ * (μ * r) ^ α = 2 * μ ^ α := by
      rw [hθ, mul_pow]
      field_simp
    have hRight : C * Real.exp (v - μ * r) * (μ * r) ^ α =
        C * Real.exp v * ((μ * r) ^ α * Real.exp (-(μ * r))) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    rwa [hLeft, hRight] at hScaled
  have hArg : Tendsto (fun r : ℕ => μ * (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hμ
  have hLimit : Tendsto
      (fun r : ℕ => C * Real.exp v * ((μ * r) ^ α * Real.exp (-(μ * r)))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero α).comp hArg).const_mul
      (C * Real.exp v)
    simpa only [mul_zero, Function.comp_def] using h
  have hContra : 2 * μ ^ α ≤ 0 :=
    ge_of_tendsto hLimit (eventually_atTop.mpr ⟨2, hLower⟩)
  linarith [pow_pos hμ α]

/-- For `α = 1/2` the corner entry reaches size one outside every linear cone `r ≤ v t`. -/
theorem no_linear_cone_half (v : ℝ) :
    ∃ (r : ℕ) (t : ℝ), 1 ≤ r ∧ 0 ≤ t ∧ v * t < r ∧
      ‖isingCommutator (powerCoupling (1 / 2) r * t) (0, 0) (1, 1)‖ = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (v * (Real.pi / 12)))
  have hmOne : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmV : v * (Real.pi / 12) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hmPos : (0 : ℝ) < m := by linarith
  have hmNat : 1 ≤ m := by exact_mod_cast hmOne.le
  refine ⟨m ^ 2, Real.pi / 12 * m, Nat.one_le_pow _ _ hmNat, by positivity, ?_, ?_⟩
  · push_cast
    nlinarith
  · have hCoupling : powerCoupling (1 / 2) (m ^ 2) = (m : ℝ)⁻¹ := by
      rw [powerCoupling, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      push_cast
      rw [Real.sqrt_sq hmPos.le]
    have hAngle : 2 * ((m : ℝ)⁻¹ * (Real.pi / 12 * m)) = Real.pi / 6 := by
      field_simp
      ring
    rw [hCoupling, norm_isingCommutator_corner, hAngle, Real.sin_pi_div_six]
    norm_num

end Coelestis.QuantumInformation
