import Coelestis.QuantumFieldTheory.WardMomentumConvolution

/-!
# Tests for the momentum-space Ward identity

Non-vacuity: on `ZMod 2` the local kernel `K = 2 δ₀` and `S = ½ δ₀` are mutual convolution
inverses, so `ward_inverse_convolution_symbol` and `ward_finite_momentum_vertex` apply.
Known answers: the symbols of `2 δ₀` and `½ δ₀` are `2` and `½` at every character, and the
trivial character is an eigenmode of `2 δ₀` with eigenvalue `2`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The scalar pair `2 δ₀`, `½ δ₀` satisfies the convolution inverse premise. -/
private theorem scalar_pair_inverse (f : ZMod 2 → ℂ) (x : ZMod 2) :
    wardPeriodicConvolution (fun r => if r = 0 then 2 else 0)
      (wardPeriodicConvolution (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) f) x = f x := by
  simp [wardPeriodicConvolution, ite_mul, Finset.sum_ite_eq', sub_zero] <;> norm_num

/-- Known answer: the symbol of `½ δ₀` is `½`. -/
example (p : AddChar (ZMod 2) ℂ) :
    wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) p = (2 : ℂ)⁻¹ := by
  simp [wardPeriodicSymbol, ite_mul, Finset.sum_ite_eq']

/-- Known answer: the symbol of `2 δ₀` is `2`. -/
example (p : AddChar (ZMod 2) ℂ) :
    wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ) else 0) p = 2 := by
  simp [wardPeriodicSymbol, ite_mul, Finset.sum_ite_eq']

/-- Through `ward_convolution_character`: the trivial character has eigenvalue `2`. -/
example (x : ZMod 2) :
    wardPeriodicConvolution (fun r => if r = 0 then (2 : ℂ) else 0) (1 : AddChar (ZMod 2) ℂ) x =
      2 := by
  rw [ward_convolution_character]
  simp [wardPeriodicSymbol, ite_mul, Finset.sum_ite_eq']

/-- Non-vacuity of the inverse-symbol theorem on the scalar pair. -/
example (p : AddChar (ZMod 2) ℂ) :
    wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ) else 0) p =
      (wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) p)⁻¹ :=
  ward_inverse_convolution_symbol _ _ scalar_pair_inverse p

/-- Non-vacuity of the vertex theorem: for a local kernel both inverse symbols equal `2`,
so the gauge derivative vanishes. -/
example (p q : AddChar (ZMod 2) ℂ) (x : ZMod 2) :
    HasDerivAt (wardGaugedFourierMode (fun r => if r = 0 then (2 : ℂ) else 0) p q x)
      ((p * q) x * ((wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) (p * q))⁻¹ -
        (wardPeriodicSymbol (fun r => if r = 0 then (2 : ℂ)⁻¹ else 0) p)⁻¹)) 0 :=
  ward_finite_momentum_vertex _ _ scalar_pair_inverse p q x

/-- A non-local kernel on `Fin 2`: `K = 2 δ₀ + δ₁` has convolution inverse
`S = (2 δ₀ - δ₁) / 3`. -/
private theorem nonlocal_pair_inverse (f : Fin 2 → ℂ) (x : Fin 2) :
    wardPeriodicConvolution (fun r => if r = 0 then (2 : ℂ) else 1)
      (wardPeriodicConvolution (fun r => if r = 0 then (2 / 3 : ℂ) else -1 / 3) f) x = f x := by
  fin_cases x <;>
    simp [wardPeriodicConvolution, Fin.sum_univ_two, show (-1 - 1 : Fin 2) = 0 by decide,
      show (-1 : Fin 2) = 1 by decide] <;> ring

/-- Known answer for the non-local pair at the trivial character: `K̂ = 3`, `Ŝ = 1/3`,
consistent with the inverse-symbol theorem. -/
example :
    wardPeriodicSymbol (fun r : Fin 2 => if r = 0 then (2 : ℂ) else 1) 1 = 3 ∧
      wardPeriodicSymbol (fun r : Fin 2 => if r = 0 then (2 : ℂ) else 1) 1 =
        (wardPeriodicSymbol (fun r : Fin 2 => if r = 0 then (2 / 3 : ℂ) else -1 / 3) 1)⁻¹ := by
  refine ⟨?_, ward_inverse_convolution_symbol _ _ nonlocal_pair_inverse 1⟩
  simp [wardPeriodicSymbol, Fin.sum_univ_two]
  norm_num

/-- The vertex theorem for the non-local kernel, at arbitrary characters. -/
example (p q : AddChar (Fin 2) ℂ) (x : Fin 2) :
    HasDerivAt (wardGaugedFourierMode (fun r => if r = 0 then (2 : ℂ) else 1) p q x)
      ((p * q) x *
        ((wardPeriodicSymbol (fun r => if r = 0 then (2 / 3 : ℂ) else -1 / 3) (p * q))⁻¹ -
          (wardPeriodicSymbol (fun r => if r = 0 then (2 / 3 : ℂ) else -1 / 3) p)⁻¹)) 0 :=
  ward_finite_momentum_vertex _ _ nonlocal_pair_inverse p q x

end Coelestis.QuantumFieldTheory
