import Coelestis.CondensedMatter.HaldaneBlochGaugeCharts
import Coelestis.CondensedMatter.HaldaneValleyIndex

/-!
# CD-14 · Occupied-band projector curvature and Haldane valley values

For the lower-band projector (1 − n·σ)/2, with n the normalized Bloch
vector, use the Berry-curvature convention i tr(P [∂₁P, ∂₂P]).
The Pauli-matrix expression reduces to half the signed scalar triple
product. At a valley only the planar Jacobian and the signed mass enter
the curvature: the omitted derivatives of the third component cancel.
The integral of the curvature over the Brillouin torus remains separate.
-/

set_option autoImplicit false
open Complex Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

noncomputable def haldaneOccupiedProjector (nx ny nz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - haldanePauliMatrix nx ny nz)

noncomputable def haldaneProjectorTangent (ax ay az : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-1 / 2 : ℂ) • haldanePauliMatrix ax ay az

noncomputable def haldaneOccupiedCurvature (nx ny nz ax ay az bx bY bz : ℝ) : ℂ :=
  let P := haldaneOccupiedProjector nx ny nz
  let A := haldaneProjectorTangent ax ay az
  let B := haldaneProjectorTangent bx bY bz
  I * Matrix.trace (P * (A * B - B * A))

theorem haldane_occupied_curvature_formula (nx ny nz ax ay az bx bY bz : ℝ) :
    haldaneOccupiedCurvature nx ny nz ax ay az bx bY bz =
      ((nx * (ay * bz - az * bY) + ny * (az * bx - ax * bz) +
        nz * (ax * bY - ay * bx)) / 2 : ℝ) := by
  apply Complex.ext <;>
    norm_num [haldaneOccupiedCurvature, haldaneOccupiedProjector, haldaneProjectorTangent,
      haldanePauliMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im] <;> ring

theorem haldane_occupied_curvature_valley (m c x₁ y₁ x₂ y₂ dz₁ dz₂ : ℝ)
    (hu : x₁ ^ 2 + y₁ ^ 2 = 1) (hv : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hre : 1 + x₁ + x₂ = 0) (him : y₁ + y₂ = 0)
    (hgap : haldaneMass m c x₁ y₁ x₂ y₂ ≠ 0) :
    let M := haldaneMass m c x₁ y₁ x₂ y₂
    haldaneOccupiedCurvature 0 0 (M / |M|)
      (-y₁ / |M|) (x₁ / |M|) dz₁ (-y₂ / |M|) (x₂ / |M|) dz₂ =
      ((M / |M|) * y₁ / (2 * M ^ 2) : ℝ) := by
  let M := haldaneMass m c x₁ y₁ x₂ y₂
  change haldaneOccupiedCurvature 0 0 (M / |M|)
    (-y₁ / |M|) (x₁ / |M|) dz₁ (-y₂ / |M|) (x₂ / |M|) dz₂ = _
  rw [haldane_occupied_curvature_formula]
  apply Complex.ofReal_inj.mpr
  simp only [zero_mul, zero_add]
  have hJ := (haldane_valley_mass_orientation m c x₁ y₁ x₂ y₂ hu hv hre him).2.2.2.2.1
  have hAbs : |M| ≠ 0 := abs_ne_zero.mpr hgap
  calc
    _ = (M / |M|) * haldanePlanarJacobian x₁ y₁ x₂ y₂ / (2 * |M| ^ 2) := by
      unfold haldanePlanarJacobian
      field_simp [hAbs] <;> ring
    _ = _ := by rw [hJ, sq_abs]

end Coelestis.CondensedMatter
