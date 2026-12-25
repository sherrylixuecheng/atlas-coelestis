import Coelestis.SolidElectronic.WannierFourierApproximation

/-! # BS-15 · Tests for entire angular Fourier approximations on the Bloch torus -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic.WannierFourierApproximationTest

open Coelestis.SolidElectronic Complex Matrix

/-- The single mode `n = (1, 0)` on the two-dimensional torus. -/
def n10 : Fin 2 → ℤ := ![1, 0]

/-- Known answer: the mode `(1, 0)` lifts to `exp (i z₀)`. -/
lemma fourier_mode (z : Fin 2 → ℂ) :
    wannierEntireFourier (Finsupp.single n10 1) z = Complex.exp (I * z 0) := by
  classical
  simp [wannierEntireFourier, n10,
    Fin.sum_univ_two]

/-- Known answer: at momentum `(π, 0)` the mode equals `e^{iπ} = -1`. -/
example : wannierEntireFourier (Finsupp.single n10 1) ![(Real.pi : ℂ), 0] = -1 := by
  rw [fourier_mode]
  simp [mul_comm I, Complex.exp_pi_mul_I]

/-- Witness of separate periodicity for the nonconstant mode in the first coordinate. -/
example (z : Fin 2 → ℂ) :
    wannierEntireFourier (Finsupp.single n10 1) (Function.update z 0 (z 0 + 2 * Real.pi)) =
      wannierEntireFourier (Finsupp.single n10 1) z :=
  wannier_entire_fourier_periodic _ 0 z

/-! ### A concrete projected frame

One momentum coordinate, two orbitals and one band. The projector is the constant
rank-one projector `diag(1, 0)`, and the frame is the nonconstant unit-modulus column
`(e^{2πiθ}, 0)` given by the Fourier character `mFourier 1`. -/

/-- The constant projector onto the first orbital. -/
def P (_ : Fin 1 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- The frame column `(e(θ), 0)`. -/
noncomputable def U (i : Fin 2) (_ : Fin 1) : C(UnitAddTorus (Fin 1), ℂ) :=
  if i = 0 then UnitAddTorus.mFourier (fun _ => 1) else 0

lemma norm_mFourier (k : Fin 1 → ℤ) (x : UnitAddTorus (Fin 1)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  have hMul : UnitAddTorus.mFourier k x * (starRingEnd ℂ) (UnitAddTorus.mFourier k x) = 1 := by
    rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, add_neg_cancel,
      UnitAddTorus.mFourier_zero]
    rfl
  rw [Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj, Complex.normSq_eq_norm_sq] at hMul
  have h0 := norm_nonneg (UnitAddTorus.mFourier k x)
  nlinarith [hMul]

lemma frame_mulVec (x : Fin 1 → ℝ) (w : Fin 1 → ℂ) :
    Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w =
      ![UnitAddTorus.mFourier (fun _ => 1) (wannierAngularTorus x) * w 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, U]

lemma P_mulVec (z : Fin 1 → ℂ) (v : Fin 2 → ℂ) : P z *ᵥ v = ![v 0, 0] := by
  ext i
  fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]

/-- Witness: the constant projector and the unit-modulus Fourier frame satisfy the
idempotence, fixing, lower-frame, upper-projector, periodicity and holomorphy
hypotheses together, with `A = B = 1`. -/
example : ∃ W : (Fin 1 → ℂ) → Matrix (Fin 2) (Fin 1) ℂ,
      (∀ z j, W (Function.update z j (z j + 2 * Real.pi)) = W z) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => W z i j) Set.univ) ∧
      ∀ x : Fin 1 → ℝ, P (fun i => x i) * W (fun i => x i) = W (fun i => x i) ∧
        ∀ w : Fin 1 → ℂ, W (fun i => x i) *ᵥ w = 0 → w = 0 := by
  refine wannier_projected_fourier_frame P U one_pos one_pos ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    Set.univ (fun _ _ => differentiableOn_const _)
  · intro x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, U, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x w
    rw [frame_mulVec, one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    fin_cases i
    calc ‖w 0‖ = ‖UnitAddTorus.mFourier (fun _ => 1) (wannierAngularTorus x) * w 0‖ := by
          rw [norm_mul, norm_mFourier, one_mul]
      _ ≤ _ := norm_le_pi_norm
        (![UnitAddTorus.mFourier (fun _ => 1) (wannierAngularTorus x) * w 0, 0]) 0
  · intro x v
    rw [P_mulVec, one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    fin_cases i
    · exact norm_le_pi_norm v 0
    · simp

end Coelestis.SolidElectronic.WannierFourierApproximationTest
