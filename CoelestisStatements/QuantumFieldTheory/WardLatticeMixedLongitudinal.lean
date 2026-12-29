import CoelestisStatements.QuantumFieldTheory.WardLatticeBackground

/-!
# Mixed longitudinal Ward response on a finite Peierls lattice (QF-33)

Absorb any fixed link background into the hopping kernels by multiplying
their Peierls phases. The longitudinal derivative of the full inverse
propagator then satisfies the existing first Ward identity at that
background. Applying it again in a second longitudinal direction gives
the negative double commutator with the two site-diagonal generators.

The response is for a finite weighted Peierls model. Physical use as an
inverse-propagator vertex requires a nonzero partition sum and an invertible
propagator, as in the witness. Transverse derivatives, continuum
renormalization and nonabelian identities are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

theorem ward_full_vertex_at_background (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α : ι → ℝ) (i j : ι) :
    HasDerivAt
      (fun t : ℝ => (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹ i j)
      (Complex.I * ((α i : ℂ) - (α j : ℂ)) * (wardFullPropagator w D B)⁻¹ i j) 0 := by
  sorry

theorem ward_full_mixed_longitudinal_response (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α β : ι → ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ => deriv
      (fun t : ℝ => (wardFullPropagator w D
        (fun k l => (B k l + s * (β k - β l)) + t * (α k - α l)))⁻¹ i j) 0)
      (-(((α i : ℂ) - (α j : ℂ)) * ((β i : ℂ) - (β j : ℂ))) *
        (wardFullPropagator w D B)⁻¹ i j) 0 := by
  sorry

theorem ward_full_mixed_longitudinal_double_commutator
    (w : σ → ℂ) (D : σ → Matrix ι ι ℂ) (B : ι → ι → ℝ) (α β : ι → ℝ) (i j : ι) :
    let X := Matrix.diagonal (fun k => (α k : ℂ))
    let Y := Matrix.diagonal (fun k => (β k : ℂ))
    let S := (wardFullPropagator w D B)⁻¹
    let C := Y * S - S * Y
    HasDerivAt (fun s : ℝ => deriv
      (fun t : ℝ => (wardFullPropagator w D
        (fun k l => (B k l + s * (β k - β l)) + t * (α k - α l)))⁻¹ i j) 0)
      (-(X * C - C * X) i j) 0 := by
  sorry

end Coelestis.QuantumFieldTheory
