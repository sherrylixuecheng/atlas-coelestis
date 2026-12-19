import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Weinberg–Witten axial rotation and forward limit (QF-130, supporting QF-22)

In the back-to-back frame, the complex four-vector has axial rotation weights
`(0, 0, 1, -1)`. A rank-`r` tensor component has the sum of its slot weights.
The same-helicity bra and ket supply a weight `m = 2h`, with signed helicity
`h`. We assume the resulting componentwise covariance identity and show
that each component of unequal weight vanishes.

For the forward-limit argument, assume a sequence of such tensors, linear
transport to the original frame, and convergence there to a nonzero tensor.
Only weights `|m| ≤ r` are possible, giving `|h| ≤ 1/2` for currents
and `|h| ≤ 1` for stress tensors. The linear maps encode the fact that
zero transports to zero. This does not construct the Poincaré representations,
derive the back-to-back frame or establish the nonzero forward limit from a
conserved current or energy-momentum tensor.

Reference: S. Weinberg and E. Witten, *Limits on massless particles* (1980),
DOI 10.1016/0370-2693(80)90212-9, equations (1)–(7).
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter
open scoped BigOperators Topology

/-- An axial rotation character `exp(i m θ)`. -/
noncomputable def axialRotationPhase (m : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * (m : ℂ) * Complex.I)

/-- Weights in the complex circular basis, ordered time, axial, positive and negative. -/
def axialTensorWeight {r : ℕ} (a : Fin r → Fin 4) : ℤ :=
  ∑ j, if a j = 2 then 1 else if a j = 3 then -1 else 0

/-- Covariance under all axial rotations forces each mismatched tensor component to vanish. -/
theorem weinberg_witten_component_zero {r : ℕ} (m : ℤ)
    (A : (Fin r → Fin 4) → ℂ)
    (hCov : ∀ θ a, axialRotationPhase m θ * A a =
      axialRotationPhase (axialTensorWeight a) θ * A a)
    (a : Fin r → Fin 4) (hMismatch : m ≠ axialTensorWeight a) :
    A a = 0 := by
  by_contra hNonzero
  let θ : ℝ := Real.pi / ((m : ℝ) - (axialTensorWeight a : ℝ))
  have hdiff : (m : ℝ) - (axialTensorWeight a : ℝ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hMismatch
  have hReal : θ * ((m : ℝ) - (axialTensorWeight a : ℝ)) = Real.pi :=
    div_mul_cancel₀ _ hdiff
  have hComplex : (θ : ℂ) * ((m : ℂ) - (axialTensorWeight a : ℂ)) = (Real.pi : ℂ) := by
    exact_mod_cast hReal
  have hEq := mul_right_cancel₀ hNonzero (hCov θ a)
  unfold axialRotationPhase at hEq
  have hExponent :
      (θ : ℂ) * (m : ℂ) * Complex.I -
        (θ : ℂ) * (axialTensorWeight a : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    rw [← hComplex]
    ring
  have hOne : Complex.exp ((Real.pi : ℂ) * Complex.I) = 1 := by
    rw [← hExponent, Complex.exp_sub, hEq, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_pi_mul_I] at hOne
  norm_num at hOne

/-- A nonzero forward limit of transported covariant tensors has doubled helicity at most the rank. -/
theorem weinberg_witten_forward_weight_bound {r : ℕ} (m : ℤ)
    (A : ℕ → (Fin r → Fin 4) → ℂ)
    (transport : ℕ → ((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ((Fin r → Fin 4) → ℂ))
    (forward : (Fin r → Fin 4) → ℂ)
    (hCov : ∀ n θ a, axialRotationPhase m θ * A n a =
      axialRotationPhase (axialTensorWeight a) θ * A n a)
    (hForward : Tendsto (fun n => transport n (A n)) atTop (𝓝 forward))
    (hNonzero : forward ≠ 0) :
    |m| ≤ (r : ℤ) := by
  by_contra hRank
  have hZero : ∀ n, A n = 0 := by
    intro n
    funext a
    change A n a = 0
    apply weinberg_witten_component_zero m (A n) (hCov n) a
    intro hWeight
    apply hRank
    rw [hWeight, abs_le]
    unfold axialTensorWeight
    constructor
    · calc
        -(r : ℤ) = ∑ _ : Fin r, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    · calc
        _ ≤ ∑ _ : Fin r, (1 : ℤ) := Finset.sum_le_sum fun j _ => by
          split_ifs <;> norm_num
        _ = (r : ℤ) := by simp
  have hTransport : (fun n => transport n (A n)) = fun _ => 0 := by
    funext n
    rw [hZero n, map_zero]
  rw [hTransport] at hForward
  exact hNonzero (tendsto_nhds_unique hForward tendsto_const_nhds)

end Coelestis.QuantumFieldTheory
