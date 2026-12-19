import Mathlib

/-!
# QF-33 · Momentum-space Ward identity for a finite interacting convolution

A finite periodic translation group diagonalizes a translation-invariant
propagator and its inverse on the character modes. The infinitesimal
complexified gauge variation with transfer character q carries mode p into
p+q. The coefficient is the difference of the inverse propagator symbols
at the two momenta. The complex direction represents the complex linear
extension of real gauge variations. A two-point kernel with a convolution
inverse is input. A continuum regulator limit is outside this theorem.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Finite periodic convolution with displacement r. -/
def wardPeriodicConvolution {G : Type*} [Fintype G] [AddCommGroup G]
    (K f : G → ℂ) (x : G) : ℂ :=
  ∑ r, K r * f (x - r)

/-- The Fourier multiplier of a periodic convolution. -/
def wardPeriodicSymbol {G : Type*} [Fintype G] [AddCommGroup G]
    (K : G → ℂ) (p : AddChar G ℂ) : ℂ :=
  ∑ r, K r * p (-r)

/-- Multiplying both ends of the inverse kernel by a local gauge exponential
acts on an incoming character by this finite sum. -/
noncomputable def wardGaugedFourierMode {G : Type*} [Fintype G] [AddCommGroup G]
    (K : G → ℂ) (p q : AddChar G ℂ) (x : G) (t : ℝ) : ℂ :=
  ∑ r, Complex.exp ((t : ℂ) * (q (x - r) - q x)) * K r * p (x - r)

/-- A character is an eigenmode with eigenvalue the Fourier multiplier. -/
theorem ward_convolution_character {G : Type*} [Fintype G] [AddCommGroup G]
    (K : G → ℂ) (p : AddChar G ℂ) (x : G) :
    wardPeriodicConvolution K p x = p x * wardPeriodicSymbol K p := by
  simp_rw [wardPeriodicConvolution, wardPeriodicSymbol, sub_eq_add_neg,
    AddChar.map_add_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The inverse convolution has multiplier equal to the inverse symbol.
This follows from the operator inverse relation before taking symbols. -/
theorem ward_inverse_convolution_symbol {G : Type*} [Fintype G] [AddCommGroup G]
    (K S : G → ℂ) (hInv : ∀ f x, wardPeriodicConvolution K (wardPeriodicConvolution S f) x = f x)
    (p : AddChar G ℂ) :
    wardPeriodicSymbol K p = (wardPeriodicSymbol S p)⁻¹ := by
  have h := hInv (fun x => p x) 0
  change (∑ r, K r * wardPeriodicConvolution S p (0 - r)) = p 0 at h
  simp_rw [ward_convolution_character, zero_sub, ← mul_assoc, ← Finset.sum_mul] at h
  change wardPeriodicSymbol K p * wardPeriodicSymbol S p = p 0 at h
  rw [AddChar.map_zero_eq_one] at h
  have hS : wardPeriodicSymbol S p ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  simpa only [one_div] using (eq_div_iff hS).2 h

/-- The contracted finite-volume vertex is the difference of inverse full
two-point symbols, obtained by differentiating local endpoint covariance. -/
theorem ward_finite_momentum_vertex {G : Type*} [Fintype G] [AddCommGroup G]
    (K S : G → ℂ) (hInv : ∀ f x, wardPeriodicConvolution K (wardPeriodicConvolution S f) x = f x)
    (p q : AddChar G ℂ) (x : G) :
    HasDerivAt (wardGaugedFourierMode K p q x)
      ((p * q) x * ((wardPeriodicSymbol S (p * q))⁻¹ - (wardPeriodicSymbol S p)⁻¹)) 0 := by
  have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa [Complex.real_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (1 : ℂ)
  have hTerm (r : G) :
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (q (x - r) - q x)) *
        K r * p (x - r)) ((q (x - r) - q x) * K r * p (x - r)) 0 := by
    simpa using ((hReal.mul_const (q (x - r) - q x)).cexp.mul_const (K r)).mul_const (p (x - r))
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => hTerm r)
  change HasDerivAt (wardGaugedFourierMode K p q x)
    (∑ r, (q (x - r) - q x) * K r * p (x - r)) 0 at hSum
  rw [← ward_inverse_convolution_symbol K S hInv (p * q),
    ← ward_inverse_convolution_symbol K S hInv p]
  refine hSum.congr_deriv ?_
  simp_rw [wardPeriodicSymbol, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [sub_eq_add_neg x r, AddChar.map_add_eq_mul, AddChar.mul_apply]
  ring

end Coelestis.QuantumFieldTheory
