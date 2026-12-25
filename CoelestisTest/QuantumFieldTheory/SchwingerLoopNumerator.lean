import Coelestis.QuantumFieldTheory.SchwingerLoopNumerator
import Coelestis.QuantumFieldTheory.SchwingerDiracRepresentation

/-!
Tests for `SchwingerLoopNumerator`.

A signed eight-point cubature `E p = c₀ p(0) + Σⱼ (ηⱼ s/2)(p(eⱼ) + p(-eⱼ) - 2p(0))`
has the symmetric moments `E 1 = c₀`, `E kᵢ = 0` and `E(kᵢkⱼ) = δᵢⱼ ηᵢ s`. The
matching combination of numerator values is a weak loop integral. With
Physlib's chiral Dirac representation and Minkowski frame this witnesses
all hypotheses of `schwinger_loop_numerator_integral` at once and gives
a known answer for the cubature.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

open Fermion Fermion.Dirac
open scoped Lorentz.Vector

/-- Evaluation at a loop momentum as a linear functional. -/
noncomputable def testEval (k : Fin 4 → ℝ) : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval k).toLinearMap

/-- Signed symmetric cubature with normalization `c₀` and quadratic moment `s`. -/
noncomputable def testCubature (metric : Fin 4 → ℝ) (c₀ s : ℝ) :
    MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ :=
  c₀ • testEval 0 + ∑ j, (metric j * s / 2) •
    (testEval (Pi.single j 1) + testEval (-Pi.single j 1) - (2 : ℝ) • testEval 0)

theorem testEval_apply (k : Fin 4 → ℝ) (p : MvPolynomial (Fin 4) ℝ) :
    testEval k p = MvPolynomial.eval k p := by
  simp [testEval]

/-- Known answer: the cubature has normalization `c₀`. -/
theorem testCubature_one (metric : Fin 4 → ℝ) (c₀ s : ℝ) :
    testCubature metric c₀ s 1 = c₀ := by
  simp [testCubature, testEval_apply, LinearMap.sum_apply]
  norm_num

theorem testCubature_odd (metric : Fin 4 → ℝ) (c₀ s : ℝ) (i : Fin 4) :
    testCubature metric c₀ s (MvPolynomial.X i) = 0 := by
  simp [testCubature, testEval_apply]

theorem testCubature_even (metric : Fin 4 → ℝ) (c₀ s : ℝ) (i j : Fin 4) :
    testCubature metric c₀ s (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * s else 0 := by
  have hTerm : ∀ l, testEval (Pi.single l 1) (MvPolynomial.X i * MvPolynomial.X j) +
      testEval (-Pi.single l 1) (MvPolynomial.X i * MvPolynomial.X j) -
      (2 : ℝ) * testEval 0 (MvPolynomial.X i * MvPolynomial.X j) =
      2 * ((Pi.single l 1 : Fin 4 → ℝ) i * (Pi.single l 1 : Fin 4 → ℝ) j) := by
    intro l
    simp only [testEval_apply, map_mul, MvPolynomial.eval_X, Pi.neg_apply, Pi.zero_apply,
      mul_zero]
    ring
  simp only [testCubature, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, smul_eq_mul, hTerm]
  simp only [testEval_apply, map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_add]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_apply]
  · simp [Pi.single_apply, hij]

/-- The cubature applied to a vector-valued integrand. -/
noncomputable def testCubatureVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (metric : Fin 4 → ℝ) (c₀ s : ℝ) (F : (Fin 4 → ℝ) → V) : V :=
  c₀ • F 0 + ∑ j, (metric j * s / 2) •
    (F (Pi.single j 1) + F (-Pi.single j 1) - (2 : ℝ) • F 0)

theorem testCubatureVec_weak {V : Type*} [AddCommGroup V] [Module ℝ V]
    (metric : Fin 4 → ℝ) (c₀ s : ℝ) (F : (Fin 4 → ℝ) → V) :
    IsSchwingerWeakLoopIntegral (testCubature metric c₀ s) F
      (testCubatureVec metric c₀ s F) := by
  intro φ p hp
  simp only [testCubatureVec, testCubature, map_add, map_sum, map_smul, map_sub,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, testEval_apply, hp]

/-- Coordinates of a Lorentz vector in the Schwinger frame. -/
noncomputable def testFrameCoord (w : Lorentz.Vector) (i : Fin 4) : ℝ :=
  ⟪Lorentz.Vector.basis (schwingerFrame i), w⟫ₘ

theorem testFrame_coord (w : Lorentz.Vector) :
    ∑ i, (schwingerFrameMetric i * testFrameCoord w i) • schwingerFrameGamma i =
      gammaMatrix w := by
  unfold schwingerFrameMetric schwingerFrameGamma testFrameCoord
  rw [Equiv.sum_comp schwingerFrame (fun j =>
    (minkowskiMatrix j j * ⟪Lorentz.Vector.basis j, w⟫ₘ) • gammaMatrix (Lorentz.Vector.basis j))]
  conv_rhs => rw [← Lorentz.Vector.basis.sum_repr w]
  simp only [map_sum, map_smul, Lorentz.Vector.basis_repr_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lorentz.Vector.minkowskiProduct_basis_left,
    ← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]

theorem testFrame_unit :
    qedGammaSandwich schwingerFrameMetric schwingerFrameGamma (1 : Module.End ℂ Dirac) =
      (4 : ℝ) • (1 : Module.End ℂ Dirac) := by
  unfold qedGammaSandwich schwingerFrameMetric schwingerFrameGamma
  rw [Equiv.sum_comp schwingerFrame (fun j =>
    minkowskiMatrix j j • (gammaMatrix (Lorentz.Vector.basis j) * 1 *
      gammaMatrix (Lorentz.Vector.basis j)))]
  have hSingle (i : Fin 1 ⊕ Fin 3) :
      minkowskiMatrix i i • (gammaMatrix (Lorentz.Vector.basis i) * 1 *
        gammaMatrix (Lorentz.Vector.basis i)) = (1 : Module.End ℂ Dirac) := by
    rw [mul_one, gammaMatrix_mul_self, Lorentz.Vector.minkowskiProduct_basis_left,
      smul_smul, ← mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]
    simp [Lorentz.Vector.basis_apply]
  simp only [hSingle, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul (R := ℝ) 4 (1 : Module.End ℂ Dirac)).symm

theorem testFrame_metric_sq (i : Fin 4) : schwingerFrameMetric i * schwingerFrameMetric i = 1 :=
  minkowskiMatrix.η_apply_mul_η_apply_diag _

/-- Non-vacuity witness and known answer: for any Lorentz momenta, Feynman
parameters, normalization `c₀` and quadratic moment `s`, the cubature of the
Dirac-representation loop numerator equals `c₀` times the contracted numerator
plus `4 s γ^μ`. All hypotheses of `schwinger_loop_numerator_integral` hold. -/
theorem testCubature_dirac (p q k : Lorentz.Vector) (m x y c₀ s : ℝ) :
    testCubatureVec schwingerFrameMetric c₀ s
        (fun l => LinearMap.id (R := ℝ)
          (schwingerLoopNumerator schwingerFrameMetric schwingerFrameGamma
            (gammaMatrix p) (gammaMatrix q) (gammaMatrix k) m x y l)) =
      c₀ • schwingerContractedNumerator (gammaMatrix p) (gammaMatrix q) (gammaMatrix k)
          ⟪k, p⟫ₘ ⟪k, q⟫ₘ m x y + (4 * s) • gammaMatrix k := by
  have h := schwinger_loop_numerator_integral schwingerFrameMetric schwingerFrameGamma
    (LinearMap.id (R := ℝ)) (gammaMatrix p) (gammaMatrix q) (gammaMatrix k)
    (testFrameCoord p) (testFrameCoord q) (testFrameCoord k) ⟪k, p⟫ₘ ⟪k, q⟫ₘ m x y s
    (testCubature schwingerFrameMetric c₀ s) _ testFrame_metric_sq testFrame_unit
    (fun _ => gammaMatrix_anticomm _ p) (fun _ => gammaMatrix_anticomm _ q)
    (fun _ => gammaMatrix_anticomm _ k) (testFrame_coord p) (testFrame_coord q)
    (testFrame_coord k) (gammaMatrix_anticomm k p) (gammaMatrix_anticomm k q)
    (testCubature_odd _ _ _) (testCubature_even _ _ _) (testCubatureVec_weak _ _ _ _)
  rw [h, testCubature_one]
  rfl

end Coelestis.QuantumFieldTheory
