import Coelestis.QuantumFieldTheory.WardLatticeMixedLongitudinal

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def hop : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

private theorem hop_det : hop.det = 1 := by
  simp [hop, Matrix.det_fin_two_of]

private theorem hop_peierls_zero : wardPeierls hop (fun _ _ => 0) = hop := by
  ext i j
  simp [wardPeierls]

private theorem hop_full_inv :
    (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop) (fun _ _ => 0))⁻¹ = hop := by
  have hFull : wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop) (fun _ _ => 0) =
      hop⁻¹ := by
    simp [wardFullPropagator, hop_peierls_zero, hop_det]
  rw [hFull, Matrix.nonsing_inv_nonsing_inv hop (by rw [hop_det]; exact isUnit_one)]

-- The partition is nonzero and the baseline inverse is nondegenerate.
example :
    IsUnit ((wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop)
      (fun _ _ => 0))⁻¹).det := by
  rw [hop_full_inv, hop_det]
  exact isUnit_one

-- Two different longitudinal slopes give a nonzero mixed derivative on the hopping entry.
example :
    let α : Fin 2 → ℝ := ![0, 1]
    let β : Fin 2 → ℝ := ![0, 2]
    HasDerivAt (fun s : ℝ => deriv
      (fun t : ℝ => (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hop)
        (fun k l => (0 + s * (β k - β l)) + t * (α k - α l)))⁻¹ 0 1) 0)
      (-2 : ℂ) 0 := by
  have hMixed := ward_full_mixed_longitudinal_response (fun _ : Unit => (1 : ℂ))
    (fun _ => hop) (fun _ _ => 0) (![0, 1] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℝ) 0 1
  rw [hop_full_inv] at hMixed
  norm_num [hop] at hMixed ⊢
  exact hMixed

end Coelestis.QuantumFieldTheory
