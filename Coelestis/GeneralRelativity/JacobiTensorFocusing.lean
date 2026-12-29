import Coelestis.ContinuumMechanics.MaterialJacobian
import Coelestis.GeneralRelativity.RaychaudhuriVolumeFocusing
import Lightlike.Spacetime.VariationDet
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv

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
Catalogue id: GR-18. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Matrix

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

open Coelestis.ContinuumMechanics Filter
open scoped Topology

private theorem jacobi_mul_deriv (F G : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (F' G' : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) s)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) s) (i j : Fin n) :
    HasDerivAt (fun t => (F t * G t) i j) ((F' * G s + F s * G') i j) s := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (hF i k).mul (hG k j))

private theorem jacobi_inverse_deriv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) s) (hDet : (A s).det ≠ 0) :
    ∀ i j, HasDerivAt (fun t => (A t)⁻¹ i j) ((-((A s)⁻¹ * B * (A s)⁻¹)) i j) s := by
  classical
  have hDerivDet := material_det_hasDerivAt A B s hA
  have hEntry (i j : Fin n) : ∃ v : ℝ, HasDerivAt (fun t => (A t)⁻¹ i j) v s := by
    have hRow (a b : Fin n) : HasDerivAt (fun t => (A t).updateRow j (Pi.single i 1) a b)
        ((B.updateRow j 0) a b) s := by
      simp only [Matrix.updateRow_apply]
      by_cases hj : a = j
      · simp only [hj, if_true, Pi.zero_apply]
        exact hasDerivAt_const _ _
      · simpa only [hj, if_false] using hA a b
    have hAdj := material_det_hasDerivAt (fun t => (A t).updateRow j (Pi.single i 1))
      (B.updateRow j 0) s hRow
    have hProduct := (hDerivDet.inv hDet).mul hAdj
    exact ⟨_, by simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply, Pi.mul_def, Pi.inv_def] using hProduct⟩
  choose g hg using hEntry
  let G : Matrix (Fin n) (Fin n) ℝ := g
  have hG (i j : Fin n) : HasDerivAt (fun t => (A t)⁻¹ i j) (G i j) s := hg i j
  have hEquation : B * (A s)⁻¹ + A s * G = 0 := by
    ext i j
    have hD := jacobi_mul_deriv A (fun t => (A t)⁻¹) B G s hA hG i j
    have hEv : (fun t => (A t * (A t)⁻¹) i j) =ᶠ[𝓝 s] fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      filter_upwards [hDerivDet.continuousAt.eventually_ne hDet] with t ht
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
    exact hD.unique ((hasDerivAt_const s _).congr_of_eventuallyEq hEv)
  have hSolve : G = -((A s)⁻¹ * B * (A s)⁻¹) := by
    have h := congrArg (fun Q => (A s)⁻¹ * Q) hEquation
    rw [Matrix.mul_add, Matrix.mul_zero, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hDet)] at h
    rw [Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_right h
  rw [← hSolve]
  exact hG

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
  classical
  let T : ℝ := n / (-θ₀)
  let J (s : ℝ) := (A s).det
  let U (s : ℝ) := B s * (A s)⁻¹
  let θ (s : ℝ) := (U s).trace
  let dθ (s : ℝ) := (-R s - U s * U s).trace
  have hN : 0 < n := by
    by_contra! h
    have hZero : n = 0 := by omega
    subst n
    simp [Matrix.trace] at hTheta
    linarith
  have hT : 0 < T := div_pos (by exact_mod_cast hN) (neg_pos.mpr hContracting)
  have hTheta' : θ₀ = θ 0 := hTheta
  have hInitial : θ 0 < 0 := hTheta' ▸ hContracting
  have hDetDeriv (s : ℝ) (hs : s ∈ Icc 0 T) := material_det_hasDerivAt A (B s) s (hA s hs)
  have hContinuous : ContinuousOn J (Icc 0 T) :=
    fun s hs => (hDetDeriv s hs).continuousAt.continuousWithinAt
  by_contra! hNo
  have hJPos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < J s := by
    by_contra! h
    have hSubset : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
    obtain ⟨t, ht, hZero⟩ := intermediate_value_Icc' hs.1 (hContinuous.mono hSubset)
      (show (0 : ℝ) ∈ Icc (J s) (J 0) from ⟨h, hRegular.le⟩)
    have hNotZero : t ≠ 0 := by rintro rfl; exact hRegular.ne' hZero
    exact hNo t ⟨lt_of_le_of_ne ht.1 hNotZero.symm, ht.2.trans hs.2⟩ hZero
  have hUnit (s : ℝ) (hs : s ∈ Icc 0 T) : IsUnit (A s).det := isUnit_iff_ne_zero.mpr (hJPos s hs).ne'
  have hVolume (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt J (θ s * J s) s := by
    apply material_jacobian_hasDerivAt A (U s) s
    intro i j
    simpa only [U, Matrix.nonsing_inv_mul_cancel_right _ _ (hUnit s hs)] using hA s hs i j
  have hFlowSymm (s : ℝ) (hs : s ∈ Icc 0 T) : (A s)ᵀ * B s = (B s)ᵀ * A s := by
    have hZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    ext i j
    let W (t : ℝ) := ((A t)ᵀ * B t - (B t)ᵀ * A t) i j
    have hW (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt W 0 t := by
      have hStep := (jacobi_mul_deriv (fun x => (A x)ᵀ) B (B t)ᵀ (-(R t * A t)) t
          (fun a b => hA t ht b a) (hB t ht) i j).sub
        (jacobi_mul_deriv (fun x => (B x)ᵀ) A (-(R t * A t))ᵀ (B t) t
          (fun a b => hB t ht b a) (hA t ht) i j)
      convert hStep using 1
      · rfl
      · simp only [Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_mul,
          hTidalSymm t ht, Matrix.neg_mul, Matrix.mul_assoc, Matrix.add_apply, Matrix.neg_apply]
        ring
    have hConst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hW t ht).hasDerivWithinAt) (fun _ _ => le_of_eq (norm_zero (E := ℝ))) hZero hs
    have hAtZero : W 0 = 0 := by dsimp [W]; rw [hNormal, sub_self]
    have hWs : W s = 0 := by simpa [hAtZero] using hConst
    exact sub_eq_zero.mp hWs
  have hUSymm (s : ℝ) (hs : s ∈ Icc 0 T) : (U s)ᵀ = U s := by
    have hUnitT : IsUnit ((A s)ᵀ).det := by simpa using hUnit s hs
    unfold U
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc
      _ = ((A s)ᵀ)⁻¹ * ((B s)ᵀ * A s) * (A s)⁻¹ := by
        rw [Matrix.mul_assoc (((A s)ᵀ)⁻¹) ((B s)ᵀ * A s) ((A s)⁻¹),
          Matrix.mul_nonsing_inv_cancel_right _ _ (hUnit s hs)]
      _ = B s * (A s)⁻¹ := by rw [← hFlowSymm s hs, Matrix.nonsing_inv_mul_cancel_left _ _ hUnitT]
  have hU (s : ℝ) (hs : s ∈ Icc 0 T) (i j : Fin n) :
      HasDerivAt (fun t => U t i j) ((-R s - U s * U s) i j) s := by
    have hInv := jacobi_inverse_deriv A (B s) s (hA s hs) (hJPos s hs).ne'
    have hD := jacobi_mul_deriv B (fun t => (A t)⁻¹) (-(R s * A s))
      (-((A s)⁻¹ * B s * (A s)⁻¹)) s (hB s hs) hInv i j
    have hAlg : -R s - U s * U s =
        (-(R s * A s)) * (A s)⁻¹ + B s * (-((A s)⁻¹ * B s * (A s)⁻¹)) := by
      simp only [U, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_nonsing_inv_cancel_right _ _ (hUnit s hs), sub_eq_add_neg, Matrix.mul_assoc]
    rw [hAlg]
    exact hD
  have hθ (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt θ (dθ s) s := by
    exact HasDerivAt.fun_sum (fun i _ => hU s hs i i)
  have hInequality (s : ℝ) (hs : s ∈ Icc 0 T) : dθ s ≤ -(θ s ^ 2) / (n : ℝ) := by
    have hSquare : (U s * U s).trace = ∑ i, ∑ j, U s i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hSym := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (hUSymm s hs)
      change U s j i = U s i j at hSym
      rw [hSym, pow_two]
    have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => U s i i)
    have hDiag : (∑ i, U s i i ^ 2) ≤ ∑ i, ∑ j, U s i j ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at hCS
    have hBound := hCS.trans (mul_le_mul_of_nonneg_left hDiag (Nat.cast_nonneg n))
    change (θ s) ^ 2 ≤ (n : ℝ) * (∑ i, ∑ j, U s i j ^ 2) at hBound
    unfold dθ
    rw [Matrix.trace_sub, Matrix.trace_neg, hSquare]
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    have hTidal := mul_nonneg (hTidalTrace s hs) (Nat.cast_nonneg n)
    nlinarith only [hBound, hTidal]
  have hTValue : T = n / (-θ 0) := by rw [← hTheta']
  have hFocus := raychaudhuri_volume_jacobian_vanishes J θ dθ (n : ℝ)
    (by exact_mod_cast hN) hInitial hRegular (hTValue ▸ hContinuous)
    (fun s hs => (hJPos s (hTValue.symm ▸ hs)).le)
    (fun s hs _ => hVolume s (Ico_subset_Icc_self (hTValue.symm ▸ hs)))
    (fun s hs _ => hθ s (Ico_subset_Icc_self (hTValue.symm ▸ hs)))
    (fun s hs _ => hInequality s (Ico_subset_Icc_self (hTValue.symm ▸ hs)))
  obtain ⟨s, hs, hZero⟩ := hFocus
  apply hNo s _ hZero
  change s ∈ Ioc 0 T
  rwa [hTValue]

/-- In flat space, `A(s) = 1 + s B₀` with `B₀ = !![-1, -1; 1, -1]` has initial expansion `-2` and
never becomes singular. Only the symmetry of the initial shape fails. -/
theorem jacobi_tensor_rotation_avoids_focus :
    (∀ s : ℝ, ∀ i j,
      HasDerivAt (fun x : ℝ => (!![1 - x, -x; x, 1 - x] : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j) s) ∧
    (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 ∧
    (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≠ !![-1, -1; 1, -1] ∧
    ∀ s : ℝ, 0 < (!![1 - s, -s; s, 1 - s] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  refine ⟨?_, by norm_num [Matrix.trace_fin_two], ?_, ?_⟩
  · intro s i j
    fin_cases i <;> fin_cases j
    · exact (hasDerivAt_id' s).const_sub 1
    · exact (hasDerivAt_id' s).neg
    · exact hasDerivAt_id' s
    · exact (hasDerivAt_id' s).const_sub 1
  · intro h
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) h
    norm_num at h01
  · intro s
    rw [Matrix.det_fin_two_of]
    nlinarith [sq_nonneg (s - (1 / 2 : ℝ))]

end Coelestis.GeneralRelativity
