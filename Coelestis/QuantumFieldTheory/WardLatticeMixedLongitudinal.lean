import Coelestis.QuantumFieldTheory.WardLatticeBackground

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

private theorem ward_peierls_background_add (D : Matrix ι ι ℂ)
    (B A : ι → ι → ℝ) :
    wardPeierls (wardPeierls D B) A = wardPeierls D (fun k l => B k l + A k l) := by
  ext k l
  simp only [wardPeierls, Matrix.of_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem ward_full_propagator_background_add (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B A : ι → ι → ℝ) :
    wardFullPropagator w (fun s => wardPeierls (D s) B) A =
      wardFullPropagator w D (fun k l => B k l + A k l) := by
  simp only [wardFullPropagator, ward_peierls_background_add]

theorem ward_full_vertex_at_background (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α : ι → ℝ) (i j : ι) :
    HasDerivAt
      (fun t : ℝ => (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹ i j)
      (Complex.I * ((α i : ℂ) - (α j : ℂ)) * (wardFullPropagator w D B)⁻¹ i j) 0 := by
  have hShift :
      (fun t : ℝ => (wardFullPropagator w (fun s => wardPeierls (D s) B)
        (fun k l => t * (α k - α l)))⁻¹ i j) =
      (fun t : ℝ => (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹ i j) := by
    funext t
    rw [ward_full_propagator_background_add]
  have hBase : wardFullPropagator w (fun s => wardPeierls (D s) B) (fun _ _ => 0) =
      wardFullPropagator w D B := by
    simpa only [add_zero] using
      ward_full_propagator_background_add w D B (fun _ _ => 0)
  have h := ward_full_vertex_of_gauge_background w (fun s => wardPeierls (D s) B) α i j
  rw [hShift, hBase] at h
  exact h

theorem ward_full_mixed_longitudinal_response (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α β : ι → ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ => deriv
      (fun t : ℝ => (wardFullPropagator w D
        (fun k l => (B k l + s * (β k - β l)) + t * (α k - α l)))⁻¹ i j) 0)
      (-(((α i : ℂ) - (α j : ℂ)) * ((β i : ℂ) - (β j : ℂ))) *
        (wardFullPropagator w D B)⁻¹ i j) 0 := by
  have hVertex (s : ℝ) :
      deriv (fun t : ℝ => (wardFullPropagator w D
        (fun k l => (B k l + s * (β k - β l)) + t * (α k - α l)))⁻¹ i j) 0 =
        Complex.I * ((α i : ℂ) - (α j : ℂ)) *
          (wardFullPropagator w D (fun k l => B k l + s * (β k - β l)))⁻¹ i j :=
    (ward_full_vertex_at_background w D (fun k l => B k l + s * (β k - β l)) α i j).deriv
  simp_rw [hVertex]
  have h := (ward_full_vertex_at_background w D B β i j).const_mul
    (Complex.I * ((α i : ℂ) - (α j : ℂ)))
  refine h.congr_deriv ?_
  calc
    _ = Complex.I ^ 2 *
        (((α i : ℂ) - (α j : ℂ)) * ((β i : ℂ) - (β j : ℂ))) *
          (wardFullPropagator w D B)⁻¹ i j := by ring
    _ = _ := by rw [Complex.I_sq]; ring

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
  dsimp only
  convert ward_full_mixed_longitudinal_response w D B α β i j using 1
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

end Coelestis.QuantumFieldTheory
