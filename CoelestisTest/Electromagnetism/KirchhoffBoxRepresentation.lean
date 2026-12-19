import Coelestis.Electromagnetism.KirchhoffBoxRepresentation

/-!
# Tests for EL-10 · Kirchhoff–Helmholtz boundary integral on a box

* Known answers: the partial derivative of a constant is zero; the Green current of a function
  with itself vanishes; the Green current against a constant field is `-c ∂ᵢf`.
* Witness: the constant solution `u = c` of `Δu = 0` (`k = 0`), the cube `[-1, 1]³` and the
  centre `x₀ = 0` satisfy every hypothesis of `kirchhoff_box_representation` together. The
  theorem then reads `c = -c Σᵢ (∫_{xᵢ=1} - ∫_{xᵢ=-1}) ∂ᵢG₀`, Gauss's law for the Coulomb
  kernel `G₀ = 1/(4π|x|)` through the cube; for `c = 1` this is the total outward flux
  `∮ ∂ₙG₀ dS = -1`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffBoxRepresentationTest

open MeasureTheory Set Coelestis.Electromagnetism

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem partial_const (c : ℂ) (i : Fin 3) (x : E3) : kirchhoffPartial3 (fun _ => c) i x = 0 := by
  simp [kirchhoffPartial3]

example (f : E3 → ℂ) (i : Fin 3) (x : E3) : kirchhoffGreenFlux3 f f i x = 0 := by
  simp [kirchhoffGreenFlux3]

example (f : E3 → ℂ) (c : ℂ) (i : Fin 3) (x : E3) :
    kirchhoffGreenFlux3 f (fun _ => c) i x = -(c * kirchhoffPartial3 f i x) := by
  simp [kirchhoffGreenFlux3, partial_const]

theorem laplacian_const (c : ℂ) (x : E3) : kirchhoffLaplacian3 (fun _ => c) x = 0 := by
  simp [kirchhoffLaplacian3]

/-- Witness: a constant solution with `k = 0` in the cube `[-1, 1]³` centred at the origin
satisfies all hypotheses of `kirchhoff_box_representation`. -/
theorem constant_solution_cube (c : ℂ) :
    c = ∑ i : Fin 3,
      ((∫ z in Icc ((fun _ => (-1 : ℝ)) ∘ i.succAbove) ((fun _ => (1 : ℝ)) ∘ i.succAbove),
          kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 0 (y - 0)) (fun _ => c) i
            (WithLp.toLp 2 (Fin.insertNth i (1 : ℝ) z))) -
       ∫ z in Icc ((fun _ => (-1 : ℝ)) ∘ i.succAbove) ((fun _ => (1 : ℝ)) ∘ i.succAbove),
          kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 0 (y - 0)) (fun _ => c) i
            (WithLp.toLp 2 (Fin.insertNth i (-1 : ℝ) z))) :=
  kirchhoff_box_representation 0 (fun _ => c) 0 (fun _ => -1) (fun _ => 1) contDiff_const
    (fun i => by simp) (fun x _ => by simp [laplacian_const])

/-- Gauss's law for the Coulomb kernel through the cube, as a consequence of the witness. -/
theorem coulomb_cube_flux :
    ∑ i : Fin 3,
      ((∫ z in Icc ((fun _ => (-1 : ℝ)) ∘ i.succAbove) ((fun _ => (1 : ℝ)) ∘ i.succAbove),
          kirchhoffPartial3 (fun y => kirchhoffGreen3 0 (y - 0)) i
            (WithLp.toLp 2 (Fin.insertNth i (1 : ℝ) z))) -
       ∫ z in Icc ((fun _ => (-1 : ℝ)) ∘ i.succAbove) ((fun _ => (1 : ℝ)) ∘ i.succAbove),
          kirchhoffPartial3 (fun y => kirchhoffGreen3 0 (y - 0)) i
            (WithLp.toLp 2 (Fin.insertNth i (-1 : ℝ) z))) = -1 := by
  have h := constant_solution_cube 1
  simp only [kirchhoffGreenFlux3, partial_const, mul_zero, one_mul, zero_sub,
    integral_neg, neg_sub_neg] at h
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Coelestis.Electromagnetism.KirchhoffBoxRepresentationTest
