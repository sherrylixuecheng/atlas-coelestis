import Coelestis.Electromagnetism.KirchhoffCutoffRepresentation

/-!
# Tests for EL-10 · Kirchhoff–Helmholtz cutoff representation formula

* Known answers: the local definitions agree with EL-57's `coordLaplacian3` and
  `helmholtzGreen3`; the Green function vanishes at the origin by the division convention; the
  Laplacian of a constant is zero.
* Witness: a smooth bump cutoff (`ContDiffBump` cast to `ℂ`, equal to `1` near the centre) and the
  constant solution `u = c` of `Δu = 0` (`k = 0`) satisfy every hypothesis together, and the
  theorem then gives `c = -∫ G₀(x - x₀) c Δχ(x) dx`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffCutoffRepresentationTest

open MeasureTheory Filter Real Set Coelestis.Electromagnetism
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example : kirchhoffLaplacian3 = coordLaplacian3 := rfl

example (k : ℝ) : kirchhoffGreen3 k = helmholtzGreen3 k := rfl

example (k : ℝ) : kirchhoffGreen3 k 0 = 0 := by simp [kirchhoffGreen3]

private theorem laplacian_const (c : ℂ) (x : E3) : kirchhoffLaplacian3 (fun _ => c) x = 0 := by
  simp [kirchhoffLaplacian3]

/-- Witness: a bump cutoff around `x₀` and a constant solution with `k = 0` satisfy all
hypotheses of `kirchhoff_cutoff_representation`. -/
private theorem constant_solution_bump (x₀ : E3) (f : ContDiffBump x₀) (c : ℂ) :
    c = -∫ x, kirchhoffGreen3 0 (x - x₀) *
      (2 * kirchhoffGradDot3 (fun y => ((f y : ℝ) : ℂ)) (fun _ => c) x +
        c * kirchhoffLaplacian3 (fun y => ((f y : ℝ) : ℂ)) x) := by
  have hχ : ContDiff ℝ 2 (fun y => ((f y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp f.contDiff
  have hSupp : HasCompactSupport (fun y => ((f y : ℝ) : ℂ)) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hOne : ∀ᶠ x in 𝓝 x₀, ((f x : ℝ) : ℂ) = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds x₀ f.rIn_pos] with x hx
    simp [f.one_of_mem_closedBall hx]
  exact kirchhoff_cutoff_representation 0 (fun _ => c) _ x₀ contDiff_const hχ hSupp
    (fun x _ => by simp [laplacian_const]) hOne

/-- The integrand vanishes near `x₀` for the bump cutoff. -/
example (x₀ : E3) (f : ContDiffBump x₀) (c : ℂ) :
    ∀ᶠ x in 𝓝 x₀, 2 * kirchhoffGradDot3 (fun y => ((f y : ℝ) : ℂ)) (fun _ => c) x +
      c * kirchhoffLaplacian3 (fun y => ((f y : ℝ) : ℂ)) x = 0 := by
  refine kirchhoff_cutoff_integrand_eventually_zero (fun _ => c) _ x₀ ?_
  filter_upwards [Metric.closedBall_mem_nhds x₀ f.rIn_pos] with x hx
  simp [f.one_of_mem_closedBall hx]

/-- A concrete bump exists, so the witness is not vacuous. -/
example (x₀ : E3) : Nonempty (ContDiffBump x₀) := ⟨⟨1, 2, one_pos, one_lt_two⟩⟩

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

/-- Witness with an oscillating solution: the plane wave `u = e^{i y₀}` (`k = 1`) and a bump
cutoff around the origin. The theorem recovers the known value `u(0) = 1` from the transition
layer of the cutoff: `1 = -∫ G₁(x) (2∇χ·∇u + uΔχ) dx`. -/
example (f : ContDiffBump (0 : E3)) :
    (1 : ℂ) = -∫ x, kirchhoffGreen3 1 (x - 0) *
      (2 * kirchhoffGradDot3 (fun y => ((f y : ℝ) : ℂ)) (fun y => Complex.exp (phase 1 0 y)) x +
        Complex.exp (phase 1 0 x) * kirchhoffLaplacian3 (fun y => ((f y : ℝ) : ℂ)) x) := by
  have hχ : ContDiff ℝ 2 (fun y => ((f y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp f.contDiff
  have hSupp : HasCompactSupport (fun y => ((f y : ℝ) : ℂ)) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hOne : ∀ᶠ x in 𝓝 (0 : E3), ((f x : ℝ) : ℂ) = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : E3) f.rIn_pos] with x hx
    simp [f.one_of_mem_closedBall hx]
  calc (1 : ℂ) = Complex.exp (phase 1 0 0) := by simp
    _ = _ := kirchhoff_cutoff_representation 1 (fun y => Complex.exp (phase 1 0 y)) _ 0
      (contDiff_planeWave 1 0) hχ hSupp (fun x _ => helmholtz_planeWave 1 0 x) hOne

end Coelestis.Electromagnetism.KirchhoffCutoffRepresentationTest
