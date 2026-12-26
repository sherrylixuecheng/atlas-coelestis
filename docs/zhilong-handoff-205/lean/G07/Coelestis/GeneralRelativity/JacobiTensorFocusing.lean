import Coelestis.ContinuumMechanics.MaterialJacobian
import Coelestis.GeneralRelativity.RaychaudhuriVolumeFocusing
import Lightlike.Spacetime.VariationDet
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Focal points of a Jacobi tensor (GR-18)

GR-47 assumes the volume law `J' = θ J` and the Raychaudhuri inequality. Both follow from the
matrix Jacobi equation. In a parallel orthonormal frame along a normal geodesic, the Jacobi
tensor `A` solves `A'' = -R A` with symmetric tidal matrix `R`. If `Aᵀ A' = A'ᵀ A` at time zero
(a normal congruence of a hypersurface), `tr R ≥ 0`, `det A(0) > 0` and
`θ₀ = tr (A'(0) A(0)⁻¹) < 0`, then `det A` vanishes no later than `n / |θ₀|`.

Setting: matrix functions of one real variable. The parallel frame, the identification of `A`
with the differential of the normal exponential map and the causal part of Hawking's theorem are
not formalized. For Hawking's theorem `n = 3`; for null generators in dimension four `n = 2`.
Proof sketch: `Aᵀ B - Bᵀ A` is constant, so `U = B A⁻¹` is symmetric;
`(tr U)' = -tr R - tr U² ≤ -(tr U)²/n`; Jacobi's formula gives `(det A)' = tr U det A`; apply GR-47.
Without the symmetry hypothesis the conclusion fails (last theorem).
Catalogue id: GR-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set Matrix

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

private theorem hasDerivAt_matrix_mul_entry {P Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' Q' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hP : ∀ i j, HasDerivAt (fun x => P x i j) (P' i j) s)
    (hQ : ∀ i j, HasDerivAt (fun x => Q x i j) (Q' i j) s) (i j : Fin n) :
    HasDerivAt (fun x => (P x * Q x) i j) ((P' * Q s + P s * Q') i j) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hP i k).fun_mul (hQ k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

private theorem hasDerivAt_matrix_inv_entry {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun x => A x i j) (B i j) s) (hDet : (A s).det ≠ 0) (i j : Fin n) :
    HasDerivAt (fun x => (A x)⁻¹ i j) ((-((A s)⁻¹ * B * (A s)⁻¹)) i j) s := by
  have hDiff : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) s :=
    fun i j => (hA i j).differentiableAt
  have h := (Lightlike.differentiableAt_inv_entry hDiff hDet i j).hasDerivAt
  refine h.congr_deriv ?_
  have hB : (Matrix.of fun a b => fderiv ℝ (fun y => A y a b) s 1) = B := by
    ext a b
    exact (hA a b).deriv
  have hEntry := Lightlike.fderiv_inv_entry hDiff hDet (1 : ℝ) i j
  rw [hB] at hEntry
  exact hEntry

private theorem trace_sq_ge {U : Matrix (Fin n) (Fin n) ℝ} (hSymm : Uᵀ = U) :
    U.trace ^ 2 ≤ n * (U * U).trace := by
  have hEntry (i j : Fin n) : U j i = U i j := congrFun (congrFun hSymm i) j
  have hTrace : (U * U).trace = ∑ i, ∑ j, U i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hEntry i j]
    ring
  have hDiagonal : ∑ i, U i i ^ 2 ≤ ∑ i, ∑ j, U i j ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => U i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hCauchy := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => U i i)
  rw [Finset.card_univ, Fintype.card_fin] at hCauchy
  rw [hTrace]
  calc U.trace ^ 2 = (∑ i, U i i) ^ 2 := rfl
    _ ≤ n * ∑ i, U i i ^ 2 := hCauchy
    _ ≤ n * ∑ i, ∑ j, U i j ^ 2 := mul_le_mul_of_nonneg_left hDiagonal (Nat.cast_nonneg n)

/-- A Jacobi tensor with symmetric initial shape, nonnegative tidal trace and negative initial
expansion becomes singular by time `n / |θ₀|`. -/
theorem jacobi_tensor_focal_point {A B R : ℝ → Matrix (Fin n) (Fin n) ℝ} {θ₀ : ℝ}
    (hTheta : θ₀ = (B 0 * (A 0)⁻¹).trace) (hContracting : θ₀ < 0)
    (hA : ∀ s ∈ Icc 0 (n / (-θ₀)), ∀ i j, HasDerivAt (fun x => A x i j) (B s i j) s)
    (hB : ∀ s ∈ Icc 0 (n / (-θ₀)), ∀ i j,
      HasDerivAt (fun x => B x i j) ((-(R s * A s)) i j) s)
    (hTidalSymm : ∀ s ∈ Icc 0 (n / (-θ₀)), (R s)ᵀ = R s)
    (hTidalTrace : ∀ s ∈ Icc 0 (n / (-θ₀)), 0 ≤ (R s).trace)
    (hNormal : (A 0)ᵀ * B 0 = (B 0)ᵀ * A 0)
    (hRegular : 0 < (A 0).det) :
    ∃ s ∈ Ioc 0 (n / (-θ₀)), (A s).det = 0 := by
  have hDim : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [Matrix.trace] at hTheta
      exact absurd hTheta hContracting.ne
    · exact h
  have hDimReal : (0 : ℝ) < n := Nat.cast_pos.mpr hDim
  have hEnd : 0 < (n : ℝ) / (-θ₀) := div_pos hDimReal (neg_pos.mpr hContracting)
  -- the Wronskian vanishes on the whole interval
  have hWronskian : ∀ s ∈ Icc 0 ((n : ℝ) / (-θ₀)), (A s)ᵀ * B s = (B s)ᵀ * A s := by
    have hEntry (i j : Fin n) (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) :
        HasDerivAt (fun x => ((A x)ᵀ * B x) i j - ((B x)ᵀ * A x) i j) 0 s := by
      have h₁ := hasDerivAt_matrix_mul_entry (P := fun x => (A x)ᵀ) (P' := (B s)ᵀ)
        (fun a b => hA s hs b a) (hB s hs) i j
      have h₂ := hasDerivAt_matrix_mul_entry (P := fun x => (B x)ᵀ) (P' := (-(R s * A s))ᵀ)
        (fun a b => hB s hs b a) (hA s hs) i j
      refine (h₁.fun_sub h₂).congr_deriv ?_
      have hMatrix : (B s)ᵀ * B s + (A s)ᵀ * (-(R s * A s)) =
          (-(R s * A s))ᵀ * A s + (B s)ᵀ * B s := by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, hTidalSymm s hs, Matrix.mul_neg,
          Matrix.neg_mul, Matrix.mul_assoc]
        abel
      exact sub_eq_zero.mpr (congrFun (congrFun hMatrix i) j)
    intro s hs
    ext i j
    have h := constant_of_has_deriv_right_zero
      (fun x hx => (hEntry i j x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hEntry i j x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) s hs
    have hStart := congrFun (congrFun hNormal i) j
    simp only at h
    linarith
  by_contra! hNoZero
  have hNonzero (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) : (A s).det ≠ 0 := by
    rcases hs.1.eq_or_lt with hZero | hPos
    · rw [← hZero]
      exact hRegular.ne'
    · exact hNoZero s ⟨hPos, hs.2⟩
  let U (s : ℝ) := B s * (A s)⁻¹
  have hUA (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) : U s * A s = B s :=
    Matrix.nonsing_inv_mul_cancel_right (A s) (B s) (isUnit_iff_ne_zero.mpr (hNonzero s hs))
  have hUSymm (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) : (U s)ᵀ = U s := by
    have hUnit : IsUnit (A s).det := isUnit_iff_ne_zero.mpr (hNonzero s hs)
    have hLeft : (A s)ᵀ * U s = (B s)ᵀ := by
      change (A s)ᵀ * (B s * (A s)⁻¹) = (B s)ᵀ
      rw [← Matrix.mul_assoc, hWronskian s hs, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUnit,
        Matrix.mul_one]
    have hRight : (A s)ᵀ * (U s)ᵀ = (B s)ᵀ := by
      rw [← Matrix.transpose_mul, hUA s hs]
    have hUnitT : IsUnit ((A s)ᵀ).det := by rwa [Matrix.det_transpose]
    have hCancel := congrArg (fun M => ((A s)ᵀ)⁻¹ * M) (hRight.trans hLeft.symm)
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUnitT, Matrix.one_mul] using hCancel
  have hVolume (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) :
      HasDerivAt (fun x => (A x).det) ((U s).trace * (A s).det) s := by
    apply ContinuumMechanics.material_jacobian_hasDerivAt
    intro i j
    rw [hUA s hs]
    exact hA s hs i j
  have hExpansion (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) :
      HasDerivAt (fun x => (U x).trace) (-(R s).trace - (U s * U s).trace) s := by
    have hEntry := hasDerivAt_matrix_mul_entry (hB s hs)
      (hasDerivAt_matrix_inv_entry (hA s hs) (hNonzero s hs))
    have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hEntry i i
    have hSum' : HasDerivAt (fun x => (U x).trace)
        (-(R s * A s) * (A s)⁻¹ + B s * (-((A s)⁻¹ * B s * (A s)⁻¹))).trace s := hSum
    refine hSum'.congr_deriv ?_
    have hUnit : IsUnit (A s).det := isUnit_iff_ne_zero.mpr (hNonzero s hs)
    have hFirst : -(R s * A s) * (A s)⁻¹ = -R s := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUnit, Matrix.mul_one]
    have hSecond : B s * (-((A s)⁻¹ * B s * (A s)⁻¹)) = -(U s * U s) := by
      change _ = -((B s * (A s)⁻¹) * (B s * (A s)⁻¹))
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
    rw [hFirst, hSecond, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_neg]
    ring
  have hPositive (s : ℝ) (hs : s ∈ Icc 0 ((n : ℝ) / (-θ₀))) : 0 < (A s).det := by
    by_contra hNot
    have hLe : (A s).det ≤ 0 := not_lt.mp hNot
    have hCont : ContinuousOn (fun x => (A x).det) (Icc 0 s) := fun x hx =>
      (hVolume x ⟨hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hZero⟩ := intermediate_value_Icc' hs.1 hCont ⟨hLe, hRegular.le⟩
    exact hNonzero x ⟨hx.1, hx.2.trans hs.2⟩ hZero
  have hStart : (U 0).trace = θ₀ := hTheta.symm
  have hZeroVolume := raychaudhuri_volume_jacobian_vanishes (fun s => (A s).det)
    (fun s => (U s).trace) (fun s => -(R s).trace - (U s * U s).trace) n hDimReal
    (by simpa only [hStart] using hContracting) hRegular
    (by
      simp only [hStart]
      exact fun s hs => (hVolume s hs).continuousAt.continuousWithinAt)
    (by
      simp only [hStart]
      exact fun s hs => (hPositive s hs).le)
    (by
      simp only [hStart]
      exact fun s hs _ => hVolume s ⟨hs.1, hs.2.le⟩)
    (by
      simp only [hStart]
      exact fun s hs _ => hExpansion s ⟨hs.1, hs.2.le⟩)
    (by
      simp only [hStart]
      intro s hs _
      have hs' : s ∈ Icc 0 ((n : ℝ) / (-θ₀)) := ⟨hs.1, hs.2.le⟩
      have hSquare := trace_sq_ge (hUSymm s hs')
      have hDivided : (U s).trace ^ 2 / n ≤ (U s * U s).trace := by
        rw [div_le_iff₀ hDimReal]
        linarith
      rw [neg_div]
      linarith [hTidalTrace s hs'])
  simp only [hStart] at hZeroVolume
  obtain ⟨s, hs, hZero⟩ := hZeroVolume
  exact hNoZero s hs hZero

/-- In flat space, `A(s) = 1 + s B₀` with `B₀ = !![-1, -1; 1, -1]` has initial expansion `-2` and
never becomes singular. Only the symmetry of the initial shape fails. -/
theorem jacobi_tensor_rotation_avoids_focus :
    (∀ s : ℝ, ∀ i j,
      HasDerivAt (fun x : ℝ => (!![1 - x, -x; x, 1 - x] : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j) s) ∧
    (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 ∧
    (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≠ !![-1, -1; 1, -1] ∧
    ∀ s : ℝ, 0 < (!![1 - s, -s; s, 1 - s] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s i j
    have hId := hasDerivAt_id' s
    fin_cases i <;> fin_cases j
    · simpa using hId.const_sub 1
    · simpa using hId.fun_neg
    · simpa using hId
    · simpa using hId.const_sub 1
  · norm_num [Matrix.trace_fin_two]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [Matrix.transpose_apply] at h01
  · intro s
    rw [Matrix.det_fin_two_of]
    nlinarith [sq_nonneg (2 * s - 1)]

end Coelestis.GeneralRelativity
