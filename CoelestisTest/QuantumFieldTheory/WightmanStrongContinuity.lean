import Coelestis.QuantumFieldTheory.WightmanStrongContinuity

/-! QF-09 · Strong continuity from diagonal Wightman coefficients: tests on the
non-discrete group `ℝ` acting on `ℂ` by the phases `e^{it}`. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory.WightmanStrongContinuityTest

open Coelestis.QuantumFieldTheory

/-- Multiplication by the phase `e^{it}` as a unitary of `ℂ`. -/
noncomputable def phase (t : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun v := Complex.exp (t * Complex.I) * v
  invFun v := Complex.exp (-(t * Complex.I)) * v
  map_add' v w := by ring
  map_smul' c v := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv v := by
    simp only [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv v := by
    simp only [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  norm_map' v := by
    show ‖Complex.exp (t * Complex.I) * v‖ = ‖v‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma phase_apply (t : ℝ) (v : ℂ) : phase t v = Complex.exp (t * Complex.I) * v := rfl

/-- The time-translation representation `t ↦ e^{it}` of `Multiplicative ℝ`. -/
noncomputable def U : Multiplicative ℝ →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun t := phase (Multiplicative.toAdd t)
  map_one' := by
    ext v
    simp [phase_apply]
  map_mul' s t := by
    ext v
    simp only [toAdd_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, phase_apply]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring

lemma U_apply (t : Multiplicative ℝ) (v : ℂ) :
    U t v = Complex.exp ((Multiplicative.toAdd t : ℝ) * Complex.I) * v := rfl

/-- Known answer: half a period of the phase is the parity, `U(π) 1 = -1`. -/
example : U (Multiplicative.ofAdd Real.pi) 1 = -1 := by
  simp [U_apply, Complex.exp_pi_mul_I]

/-- Known answer: the diagonal coefficient at `t = π/2` on the vector `1` is
`⟪i, 1⟫ = conj i = -i`. -/
example : ⟪U (Multiplicative.ofAdd (Real.pi / 2)) 1, 1⟫_ℂ = -Complex.I := by
  simp [U_apply]

/-- Witness on the non-discrete group `ℝ`: the diagonal coefficients
`t ↦ conj(e^{it} a) a = e^{-it} |a|²` are continuous at the identity for every vector
of the dense family `id`, so the action is strongly continuous. -/
example : Continuous (fun g => U g (1 + Complex.I)) := by
  refine wightman_strong_continuity U id denseRange_id ?_ (1 + Complex.I)
  intro a
  have hCont : Continuous (fun g : Multiplicative ℝ => ⟪U g (id a), id a⟫_ℂ) := by
    simp only [U_apply, id, inner]
    fun_prop
  exact hCont.continuousAt

end Coelestis.QuantumFieldTheory.WightmanStrongContinuityTest
