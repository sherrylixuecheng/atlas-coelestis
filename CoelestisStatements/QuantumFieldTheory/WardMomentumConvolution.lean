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
  sorry

/-- The inverse convolution has multiplier equal to the inverse symbol.
This follows from the operator inverse relation before taking symbols. -/
theorem ward_inverse_convolution_symbol {G : Type*} [Fintype G] [AddCommGroup G]
    (K S : G → ℂ) (hInv : ∀ f x, wardPeriodicConvolution K (wardPeriodicConvolution S f) x = f x)
    (p : AddChar G ℂ) :
    wardPeriodicSymbol K p = (wardPeriodicSymbol S p)⁻¹ := by
  sorry

/-- The contracted finite-volume vertex is the difference of inverse full
two-point symbols, obtained by differentiating local endpoint covariance. -/
theorem ward_finite_momentum_vertex {G : Type*} [Fintype G] [AddCommGroup G]
    (K S : G → ℂ) (hInv : ∀ f x, wardPeriodicConvolution K (wardPeriodicConvolution S f) x = f x)
    (p q : AddChar G ℂ) (x : G) :
    HasDerivAt (wardGaugedFourierMode K p q x)
      ((p * q) x * ((wardPeriodicSymbol S (p * q))⁻¹ - (wardPeriodicSymbol S p)⁻¹)) 0 := by
  sorry

end Coelestis.QuantumFieldTheory
