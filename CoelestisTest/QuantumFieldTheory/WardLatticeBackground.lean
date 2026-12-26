import Coelestis.QuantumFieldTheory.WardLatticeBackground

/-! QF-158 · Tests for the lattice background-field Ward identity.

One configuration with weight one, the invertible hopping matrix `[[1, 1], [0, 1]]`
(determinant one, so the partition sum is nonzero) and gauge function `α = (0, 1)`.
The full propagator is the inverse kernel, its inverse is the kernel, and the
off-diagonal vertex is `i (0 − 1) · 1 = −i ≠ 0`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def hop : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

private theorem hop_det : hop.det = 1 := by
  simp [hop, Matrix.det_fin_two_of]

private theorem hop_peierls_zero : wardPeierls hop (fun _ _ => 0) = hop := by
  ext i j
  simp [wardPeierls]

/-- Known answer: with nonzero partition sum the full propagator is `hop⁻¹`. -/
private theorem hop_full : wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop)
    (fun _ _ => 0) = hop⁻¹ := by
  simp [wardFullPropagator, hop_peierls_zero, hop_det]

private theorem hop_full_inv : (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop)
    (fun _ _ => 0))⁻¹ = hop := by
  rw [hop_full, Matrix.nonsing_inv_nonsing_inv hop (by rw [hop_det]; exact isUnit_one)]

/-- Non-vacuity and known answer: the off-diagonal vertex is `−i`, not zero. -/
example : HasDerivAt
    (fun t : ℝ => (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop)
      (fun k l => t * ((![0, 1] : Fin 2 → ℝ) k - (![0, 1] : Fin 2 → ℝ) l)))⁻¹ 0 1)
    (-Complex.I) 0 := by
  have hVertex := ward_full_vertex_of_gauge_background (fun _ : Unit => (1 : ℂ))
    (fun _ => hop) (![0, 1] : Fin 2 → ℝ) 0 1
  rw [hop_full_inv] at hVertex
  convert hVertex using 1
  simp [hop]

example : (-Complex.I : ℂ) ≠ 0 := by simp

end Coelestis.QuantumFieldTheory
