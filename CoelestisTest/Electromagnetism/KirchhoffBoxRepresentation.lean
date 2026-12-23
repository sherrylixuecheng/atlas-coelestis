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

private theorem partial_const (c : ℂ) (i : Fin 3) (x : E3) : kirchhoffPartial3 (fun _ => c) i x = 0 := by
  simp [kirchhoffPartial3]

example (f : E3 → ℂ) (i : Fin 3) (x : E3) : kirchhoffGreenFlux3 f f i x = 0 := by
  simp [kirchhoffGreenFlux3]

example (f : E3 → ℂ) (c : ℂ) (i : Fin 3) (x : E3) :
    kirchhoffGreenFlux3 f (fun _ => c) i x = -(c * kirchhoffPartial3 f i x) := by
  simp [kirchhoffGreenFlux3, partial_const]

private theorem laplacian_const (c : ℂ) (x : E3) : kirchhoffLaplacian3 (fun _ => c) x = 0 := by
  simp [kirchhoffLaplacian3]

/-- Witness: a constant solution with `k = 0` in the cube `[-1, 1]³` centred at the origin
satisfies all hypotheses of `kirchhoff_box_representation`. -/
private theorem constant_solution_cube (c : ℂ) :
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
private theorem coulomb_cube_flux :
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

/-! ### Non-degenerate witness: a plane wave `e^{i k y_j}` with `k ≠ 0` -/

/-- Laplacian of `exp ∘ φ` for a real-linear phase `φ`: `Δ e^{φ} = (Σᵢ φ(eᵢ)²) e^{φ}`. -/
private theorem laplacian_cexp (φ : E3 →L[ℝ] ℂ) (x : E3) :
    kirchhoffLaplacian3 (fun y => Complex.exp (φ y)) x =
      (∑ i : Fin 3, φ (EuclideanSpace.single i 1) ^ 2) * Complex.exp (φ x) := by
  have h1 : ∀ y, fderiv ℝ (fun y => Complex.exp (φ y)) y = Complex.exp (φ y) • φ :=
    fun y => (φ.hasFDerivAt.cexp).fderiv
  have h2 : ∀ v : E3, fderiv ℝ (fun y => Complex.exp (φ y) * φ v) x =
      φ v • Complex.exp (φ x) • φ :=
    fun v => ((φ.hasFDerivAt.cexp).mul_const (φ v)).fderiv
  simp only [kirchhoffLaplacian3, h1, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The phase `y ↦ i k y_j` as a real-linear map. -/
private noncomputable def phase (k : ℝ) (j : Fin 3) : E3 →L[ℝ] ℂ :=
  (Complex.I * k) • (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

private theorem phase_apply (k : ℝ) (j : Fin 3) (y : E3) :
    phase k j y = Complex.I * k * (y j : ℂ) := by
  simp [phase]

/-- Known answer: the plane wave `e^{i k y_j}` solves `Δu + k²u = 0` everywhere. -/
private theorem helmholtz_planeWave (k : ℝ) (j : Fin 3) (x : E3) :
    kirchhoffLaplacian3 (fun y => Complex.exp (phase k j y)) x +
      (k : ℂ) ^ 2 * Complex.exp (phase k j x) = 0 := by
  rw [laplacian_cexp]
  have hsum : (∑ i : Fin 3, phase k j (EuclideanSpace.single i 1) ^ 2) = -(k : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [phase_apply, mul_pow]
    · intro i _ hij
      simp [phase_apply, hij.symm]
    · simp
  rw [hsum]
  ring

private theorem contDiff_planeWave (k : ℝ) (j : Fin 3) :
    ContDiff ℝ 2 (fun y => Complex.exp (phase k j y)) :=
  Complex.contDiff_exp.comp (phase k j).contDiff

/-- Witness with an oscillating solution: the plane wave `u = e^{i y₀}` (`k = 1`) in the cube
`[-1, 1]³`, observed at the centre. The six face fluxes of the outgoing Green current
reproduce the known value `u(0) = 1`. -/
example :
    (1 : ℂ) = ∑ i : Fin 3,
      ((∫ z in Icc ((fun _ => (-1 : ℝ)) ∘ i.succAbove) ((fun _ => (1 : ℝ)) ∘ i.succAbove),
          kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 1 (y - 0))
            (fun y => Complex.exp (phase 1 0 y)) i
            (WithLp.toLp 2 (Fin.insertNth i (1 : ℝ) z))) -
       ∫ z in Icc ((fun _ => (-1 : ℝ)) ∘ i.succAbove) ((fun _ => (1 : ℝ)) ∘ i.succAbove),
          kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 1 (y - 0))
            (fun y => Complex.exp (phase 1 0 y)) i
            (WithLp.toLp 2 (Fin.insertNth i (-1 : ℝ) z))) :=
  calc (1 : ℂ) = Complex.exp (phase 1 0 0) := by simp
    _ = _ := kirchhoff_box_representation 1 (fun y => Complex.exp (phase 1 0 y)) 0
      (fun _ => -1) (fun _ => 1) (contDiff_planeWave 1 0) (fun i => by simp)
      (fun x _ => helmholtz_planeWave 1 0 x)

end Coelestis.Electromagnetism.KirchhoffBoxRepresentationTest
