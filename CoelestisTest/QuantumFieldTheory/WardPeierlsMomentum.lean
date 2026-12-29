import Coelestis.QuantumFieldTheory.WardPeierlsMomentum

/-! QF-158 · A nonzero forward response for one invertible hop and a
periodic two-cell example with an identity kernel and the trivial mode. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def hop : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

private def pos : Fin 2 → ℝ := ![0, 1]

private theorem hop_det : hop.det = 1 := by
  simp [hop, Matrix.det_fin_two_of]

private theorem hop_full : wardTwist (fun _ : Unit => (1 : ℂ)) (fun _ => hop) pos 0 = hop⁻¹ := by
  have h : wardPeierls hop (fun _ _ => 0) = hop := by
    ext i j
    simp [wardPeierls]
  simp [wardTwist, wardFullPropagator, h, hop_det]

example : HasDerivAt
    (fun p => (wardTwist (fun _ : Unit => (1 : ℂ)) (fun _ => hop) pos p)⁻¹)
    (wardTwistVertex (fun _ : Unit => (1 : ℂ)) (fun _ => hop) pos 0 0) 0 := by
  have hZ : ∑ _ : Unit, (1 : ℂ) * hop.det ≠ 0 := by simp [hop_det]
  have hS : IsUnit (wardTwist (fun _ : Unit => (1 : ℂ)) (fun _ => hop) pos 0).det := by
    rw [hop_full, Matrix.det_nonsing_inv, hop_det, Ring.inverse_one]
    exact isUnit_one
  exact (ward_peierls_momentum_vertex _ _ _ 0 hZ hS).2.2.2.2.2

example : wardTwistVertex (fun _ : Unit => (1 : ℂ)) (fun _ => hop) pos 0 0 0 1 =
    -Complex.I := by
  rw [ward_peierls_forward_commutator, hop_full,
    Matrix.nonsing_inv_nonsing_inv hop (by rw [hop_det]; exact isUnit_one)]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp [pos, hop]

private abbrev Cell := ZMod 2 × Unit

private theorem identity_twist :
    wardTwist (fun _ : Unit => (1 : ℂ)) (fun _ => (1 : Matrix Cell Cell ℂ))
      (fun _ => 0) 0 = 1 := by
  have h : wardPeierls (1 : Matrix Cell Cell ℂ) (fun _ _ => 0) = 1 := by
    ext i j
    simp [wardPeierls]
  simp [wardTwist, wardFullPropagator, h]

example : HasDerivAt
    (fun p => wardOriginBlock (wardTwist (fun _ : Unit => (1 : ℂ))
      (fun _ => (1 : Matrix Cell Cell ℂ)) (fun _ => 0) p)⁻¹)
    (wardOriginBlock (wardTwistVertex (fun _ : Unit => (1 : ℂ))
      (fun _ => (1 : Matrix Cell Cell ℂ)) (fun _ => 0) 0 0)) 0 := by
  refine (ward_peierls_fourier_vertex (fun _ : Unit => (1 : ℂ))
    (fun _ => (1 : Matrix Cell Cell ℂ)) (fun _ => 0) 0 (by simp) ?_ ?_
    (1 : AddChar (ZMod 2) ℂ) (by simp)).2.2.2
  · rw [identity_twist, Matrix.det_one]
    exact isUnit_one
  · intro r s a b
    rw [identity_twist, inv_one]
    simp [Matrix.one_apply, Prod.ext_iff, eq_comm, sub_eq_zero]

end Coelestis.QuantumFieldTheory
