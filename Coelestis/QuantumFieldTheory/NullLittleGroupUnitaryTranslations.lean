import Mathlib
import Coelestis.QuantumFieldTheory.NullLittleGroupFiniteWeights

/-!
# QF-02 · Finite-dimensional unitary null translations

For a strongly continuous finite-dimensional unitary representation of
the null translation group, the self-adjoint imaginary parts commute.
Their common eigenspaces span by Mathlib's joint spectral theorem.
Rotation covariance constrains each rotating eigenvalue to a finite
spectrum. The half-turn reverses its sign, so the imaginary parts vanish,
and divisibility forces the translations to act trivially. This derives
the finite-dimensional translation obstruction from the representation
itself. Induction to the Poincaré group and infinite-dimensional
continuous-spin little-group representations require separate arguments.
-/

set_option autoImplicit false
open scoped InnerProductSpace
open Module.End

namespace Coelestis.QuantumFieldTheory

/-- In finite dimension continuous null translations act trivially in the
presence of an invertible rotation action satisfying little-group covariance. -/
theorem nullLittleGroup_unitaryTranslations_trivial {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ℂ → E ≃ₗᵢ[ℂ] E) (R : ℝ → E ≃ₗ[ℂ] E)
    (hZero : ∀ v, T 0 v = v)
    (hAdd : ∀ z w v, T (z + w) v = T z (T w v))
    (hCont : ∀ v, Continuous (fun z => T z v))
    (hCov : ∀ θ z v, T (nullLittleTranslationRotate θ z) (R θ v) = R θ (T z v)) :
    ∀ z v, T z v = v := by
  let A (z : ℂ) : Module.End ℂ E := (T z).toLinearMap
  let K (z : ℂ) : Module.End ℂ E := Complex.I • (A z - A (-z))
  have hAdj (z : ℂ) : (A z).adjoint = A (-z) := by
    dsimp [A]
    rw [(T z).adjoint_toLinearMap_eq_symm]
    ext v
    apply (T z).injective
    change T z ((T z).symm v) = T z (T (-z) v)
    rw [(T z).apply_symm_apply, ← hAdd, add_neg_cancel, hZero]
  have hSym (z : ℂ) : (K z).IsSymmetric := by
    have he : star (K z) = K z := by
      simp [K, star_smul, star_sub, LinearMap.star_eq_adjoint, hAdj,
        Complex.conj_I, neg_smul, smul_sub, sub_eq_add_neg, add_comm]
    exact (LinearMap.eq_adjoint_iff (K z) (K z)).mp
      (show K z = (K z).adjoint by simpa only [LinearMap.star_eq_adjoint] using he.symm)
  have hComm (z w : ℂ) : Commute (A z) (A w) := by
    change A z * A w = A w * A z
    ext v
    change T z (T w v) = T w (T z v)
    rw [← hAdd, ← hAdd, add_comm]
  have hKComm : Pairwise (fun z w => Commute (K z) (K w)) := by
    intro z w _
    have h := ((hComm z w).sub_right (hComm z (-w))).sub_left
      ((hComm (-z) w).sub_right (hComm (-z) (-w)))
    exact (h.smul_left Complex.I).smul_right Complex.I
  have hSpan := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hSym hKComm
  have hKCov (θ : ℝ) (z : ℂ) (v : E) :
      K (nullLittleTranslationRotate θ z) (R θ v) = R θ (K z v) := by
    have hNeg : -(nullLittleTranslationRotate θ z) = nullLittleTranslationRotate θ (-z) := by
      simp [nullLittleTranslationRotate]
    simp only [K, A, LinearMap.smul_apply, LinearMap.sub_apply, hNeg, map_sub, map_smul]
    change Complex.I •
      (T (nullLittleTranslationRotate θ z) (R θ v) -
        T (nullLittleTranslationRotate θ (-z)) (R θ v)) =
      Complex.I • (R θ (T z v) - R θ (T (-z) v))
    rw [hCov θ z v, hCov θ (-z) v]
  have hKernel (z : ℂ) : K z = 0 := by
    suffices h : (⊤ : Submodule ℂ E) ≤ LinearMap.ker (K z) by
      ext v
      change K z v = 0
      exact LinearMap.mem_ker.mp (h (by simp))
    rw [← hSpan]
    apply iSup_le
    intro χ v hv
    have he (w : ℂ) : K w v = χ w • v :=
      mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hv) w)
    rw [LinearMap.mem_ker]
    by_cases hv0 : v = 0
    · simp [hv0]
    have hn : ⟪v, v⟫_ℂ ≠ 0 := by
      exact fun h => hv0 (inner_self_eq_zero.mp h)
    have hχ : Continuous χ := by
      have hc : Continuous (fun w => ⟪v, K w v⟫_ℂ / ⟪v, v⟫_ℂ) := by
        apply Continuous.div_const
        apply continuous_const.inner
        exact continuous_const.smul ((hCont v).sub ((hCont v).comp continuous_neg))
      have heq (w : ℂ) : ⟪v, K w v⟫_ℂ / ⟪v, v⟫_ℂ = χ w := by
        rw [he, inner_smul_right, mul_div_cancel_right₀ _ hn]
      simpa only [heq] using hc
    have hWeight (θ : ℝ) : (K z).HasEigenvalue (χ (nullLittleTranslationRotate θ z)) := by
      let w := (R θ).symm v
      have hR : R θ w = v := (R θ).apply_symm_apply v
      apply hasEigenvalue_of_hasEigenvector (x := w)
      refine ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
      · apply (R θ).injective
        rw [map_smul, ← hKCov, hR, he]
      · intro h
        apply hv0
        rw [← hR, h, map_zero]
    have hd : IsDiscrete {μ | (K z).HasEigenvalue μ} := (K z).finite_hasEigenvalue.isDiscrete
    have hc : Continuous (fun θ => χ (nullLittleTranslationRotate θ z)) :=
      hχ.comp (by unfold nullLittleTranslationRotate; fun_prop)
    have hEven : χ z = χ (-z) := by
      have hconst := isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn
        (fun θ _ => hWeight θ) (x := (0 : ℝ)) (y := Real.pi) (by simp) (by simp)
      simpa [nullLittleTranslationRotate, Complex.exp_pi_mul_I] using hconst
    have hOdd : K (-z) v = -(K z v) := by
      simp [K, smul_sub, neg_sub]
    rw [he (-z), ← hEven, ← he z] at hOdd
    have h2 : (2 : ℂ) • K z v = 0 := by
      simpa only [two_smul] using
        (add_eq_zero_iff_eq_neg.mpr hOdd : K z v + K z v = 0)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hEven (w : ℂ) (v : E) : T w v = T (-w) v := by
    have heq := LinearMap.congr_fun (hKernel w) v
    change Complex.I • (T w v - T (-w) v) = 0 at heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left Complex.I_ne_zero)
  intro z v
  calc
    T z v = T (z / 2) (T (z / 2) v) := by
      rw [← hAdd, show z / 2 + z / 2 = z by ring]
    _ = T (z / 2) (T (-(z / 2)) v) := congrArg (T (z / 2)) (hEven (z / 2) v)
    _ = v := by rw [← hAdd, add_neg_cancel, hZero]

end Coelestis.QuantumFieldTheory
