import Coelestis.QuantumFieldTheory.QuadraticScatteringCharge

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open QuadraticScatteringCharge

private def euclidean : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ

private theorem axis_charge (i : Fin 3) : pairCharge euclidean (axis i) = 2 := by
  norm_num [pairCharge, euclidean, axis, neg_dotProduct, dotProduct_neg, single_dotProduct]

private theorem mixed_charge (i j : Fin 3) (hij : i ≠ j) :
    pairCharge euclidean (mixed i j) = 2 := by
  norm_num [pairCharge, euclidean, mixed, neg_dotProduct, dotProduct_neg,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, axis,
    single_dotProduct, Pi.single_apply, hij, Ne.symm hij, smul_eq_mul]

/-- The Euclidean form satisfies every transition constraint and has a nonzero coefficient. -/
example : euclidean (axis 1) (axis 1) = euclidean (axis 0) (axis 0) ∧
    euclidean (axis 0) (axis 0) = 1 := by
  constructor
  · simpa using quadratic_scattering_charge_isotropic euclidean dotProduct_comm
      (fun i => (axis_charge i).trans (axis_charge 0).symm)
      (fun i j hij => (mixed_charge i j hij).trans (axis_charge 0).symm) 1 1
  · norm_num [euclidean, axis, single_dotProduct]

/-- The off-diagonal spatial form xy′ + yx′ fails conservation at the 3–4–5 direction
even though its axial charges are all zero. -/
example :
    let x := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
    let y := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
    let B := x.smulRight y + y.smulRight x
    pairCharge B (axis 0) = 0 ∧ pairCharge B (mixed 0 1) = 48 / 25 := by
  norm_num [pairCharge, mixed, axis, Pi.single_apply, smul_eq_mul]

end Coelestis.QuantumFieldTheory
