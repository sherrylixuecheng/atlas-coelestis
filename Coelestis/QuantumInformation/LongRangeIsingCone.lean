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

Proof by GPT-6.2 Sol medium.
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

/-- The exact corner entry of the commutator. -/
theorem isingCommutator_corner (θ : ℝ) :
    isingCommutator θ (0, 0) (1, 1) = 2 * Complex.I * (Real.sin (2 * θ) : ℂ) := by
  have diagProp (s : ℝ) :
      isingPropagator s = diagonal (fun u : Fin 2 × Fin 2 =>
        Complex.exp ((((isingSign u.1 * isingSign u.2 * s : ℝ) : ℂ) * Complex.I))) := by
    unfold isingPropagator isingZZ
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext u
    rw [Pi.coe_exp]
    change NormedSpace.exp (Complex.I * (s : ℂ) * ((isingSign u.1 * isingSign u.2 : ℝ) : ℂ)) = _
    rw [← Complex.exp_eq_exp_ℂ]
    congr 1
    push_cast
    ring
  unfold isingCommutator
  simp only [diagProp, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
  simp [isingSign, isingFlip, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  rw [← Complex.exp_add, ← Complex.exp_add]
  have hForward : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hBackward : -((θ : ℂ) * Complex.I) + -((θ : ℂ) * Complex.I) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hForward, hBackward, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have hSin : Complex.sin (2 * (θ : ℂ)) = (Real.sin (2 * θ) : ℂ) := by
    rw [Complex.ofReal_sin]
    congr 1
    push_cast <;> rfl
  rw [hSin, Complex.ofReal_neg]
  ring

/-- The size of the corner entry. -/
theorem norm_isingCommutator_corner (θ : ℝ) :
    ‖isingCommutator θ (0, 0) (1, 1)‖ = 2 * |Real.sin (2 * θ)| := by
  rw [isingCommutator_corner, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- No distance-independent exponential tail bound holds for a power law of positive integer
exponent. -/
theorem no_uniform_exponential_tail (α : ℕ) (hα : 1 ≤ α) :
    ¬ ∃ C v μ : ℝ, 0 < μ ∧ ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ, 0 ≤ t →
      ‖isingCommutator (powerCoupling α r * t) (0, 0) (1, 1)‖ ≤
        C * Real.exp (v * t - μ * r) := by
  rintro ⟨C, v, μ, hμ, hEstimate⟩
  let t : ℝ := Real.pi / 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let a := C * Real.exp (v * t)
  have hPoint (r : ℕ) (hr : 1 ≤ r) : 2 ≤ a * ((r : ℝ) ^ α * Real.exp (-(μ * r))) := by
    have hR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hPowPos : 0 < (r : ℝ) ^ α := pow_pos (by linarith) _
    have hPow : 1 ≤ (r : ℝ) ^ α := one_le_pow₀ hR
    have hInv : 0 < ((r : ℝ) ^ α)⁻¹ := inv_pos.2 hPowPos
    have hInvLe : ((r : ℝ) ^ α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPow
    have hSin := Real.le_sin_mul hInv.le hInvLe
    have hCoupling : powerCoupling α r = ((r : ℝ) ^ α)⁻¹ := by
      rw [powerCoupling, Real.rpow_neg (by linarith), Real.rpow_natCast]
    have hBound := hEstimate r hr t ht
    rw [norm_isingCommutator_corner, hCoupling,
      show 2 * (((r : ℝ) ^ α)⁻¹ * t) = Real.pi / 2 * ((r : ℝ) ^ α)⁻¹ by dsimp [t]; ring,
      sub_eq_add_neg, Real.exp_add] at hBound
    have hL : 2 * ((r : ℝ) ^ α)⁻¹ ≤ C * (Real.exp (v * t) * Real.exp (-(μ * r))) :=
      (mul_le_mul_of_nonneg_left (hSin.trans (le_abs_self _)) (by norm_num)).trans hBound
    calc
      2 = (2 * ((r : ℝ) ^ α)⁻¹) * (r : ℝ) ^ α := by
        rw [mul_assoc, inv_mul_cancel₀ hPowPos.ne', mul_one]
      _ ≤ _ := by
        dsimp [a]
        convert mul_le_mul_of_nonneg_right hL hPowPos.le using 1
        ring
  have hScale : Tendsto (fun r : ℕ => μ * (r : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop).const_mul_atTop hμ
  have hDecay := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero α).comp hScale
  have hLimit : Tendsto (fun r : ℕ => a * ((r : ℝ) ^ α * Real.exp (-(μ * r)))) atTop (𝓝 0) := by
    have h := hDecay.const_mul (a / μ ^ α)
    rw [mul_zero] at h
    convert h using 1
    funext r
    simp only [Function.comp_apply, mul_pow]
    field_simp [hμ.ne']
  have hContradiction : (2 : ℝ) ≤ 0 := ge_of_tendsto hLimit (eventually_atTop.mpr ⟨1, hPoint⟩)
  norm_num at hContradiction

/-- For `α = 1/2` the corner entry reaches size one outside every linear cone `r ≤ v t`. -/
theorem no_linear_cone_half (v : ℝ) :
    ∃ (r : ℕ) (t : ℝ), 1 ≤ r ∧ 0 ≤ t ∧ v * t < r ∧
      ‖isingCommutator (powerCoupling (1 / 2) r * t) (0, 0) (1, 1)‖ = 1 := by
  let b := |v| * (Real.pi / 12)
  obtain ⟨r, hr⟩ := exists_nat_gt (max (1 : ℝ) (b ^ 2))
  have hR : (1 : ℝ) < r := (le_max_left _ _).trans_lt hr
  have hRpos : 0 < (r : ℝ) := by linarith
  have hrNat : 1 ≤ r := by exact_mod_cast hR.le
  let s := Real.sqrt (r : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hRpos
  have hsSq : s ^ 2 = (r : ℝ) := Real.sq_sqrt hRpos.le
  have hbNonneg : 0 ≤ b := by dsimp [b]; positivity
  have hb : b < s := by nlinarith [(le_max_right (1 : ℝ) (b ^ 2)).trans_lt hr]
  let t := Real.pi / 12 * s
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨r, t, hrNat, ht, ?_, ?_⟩
  · calc
      v * t ≤ |v| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht
      _ = b * s := by dsimp [b, t]; ring
      _ < s ^ 2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right hb hs
      _ = _ := hsSq
  · have hCouple : powerCoupling (1 / 2) r = s⁻¹ := by
      rw [powerCoupling, Real.rpow_neg hRpos.le, ← Real.sqrt_eq_rpow]
    rw [norm_isingCommutator_corner, hCouple,
      show 2 * (s⁻¹ * t) = Real.pi / 6 by dsimp [t]; field_simp [hs.ne']; ring,
      Real.sin_pi_div_six]
    norm_num

end Coelestis.QuantumInformation
