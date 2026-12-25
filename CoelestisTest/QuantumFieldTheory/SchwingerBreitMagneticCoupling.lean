import Coelestis.QuantumFieldTheory.SchwingerBreitMagneticCoupling
import CoelestisTest.QuantumFieldTheory.SchwingerGordonMoment

/-!
Tests for `SchwingerBreitMagneticCoupling`, in the real Clifford frame of the
Gordon test (metric `(1, -1, 1, 1)`).

* Spin-½ algebra: the frame directions `γ₀, γ₂, γ₃` square to `+1` and
  anticommute. Their generators satisfy `[J₀, J₁] = -J₂` and `Σ Jₗ² = -3/4`.
* Breit witness at unit mass: `p' = (5/4, 3/4, 0, 0)` and `p = (5/4, -3/4, 0, 0)`
  in the frame, so `p'² = p² = 1`. The transfer `p' - p = (3/2) γ₁` is spatial
  for the spatial triple `γ₁, γ₂, γ₃`. The static potential is `a̸ = γ₂`, with
  `a·p' = a·p = 0`. The on-shell map is `X ↦ Π' X Π` with `Π' = (1 + p̸')/2` and
  `Π = (1 + p̸)/2`.
* Known answer (Dirac, tree level): the on-shell matrix of `γ₂` equals the spin
  operator coupled to `q × a`, entry by entry. This is checked from explicit
  matrix entries, independently of the theorem, and the theorem then returns
  `g = 2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Spatial triple of the Breit witness. -/
noncomputable def testBreitGam : Fin 3 → TestM := ![testGamma 1, testGamma 2, testGamma 3]

/-- A Euclidean triple of the frame (all squares `+1`), for the spin algebra. -/
noncomputable def testEuclidGam : Fin 3 → TestM := ![testGamma 0, testGamma 2, testGamma 3]

theorem testGamma_anti (i j : Fin 4) (hij : i ≠ j) :
    testGamma i * testGamma j + testGamma j * testGamma i = 0 := by
  rw [testGamma_clifford, ite_eq_right_of_eq_false _ _ (eq_false hij), mul_zero, zero_smul]

theorem testBreitGam_anti (i j : Fin 3) (hij : i ≠ j) :
    testBreitGam i * testBreitGam j + testBreitGam j * testBreitGam i = 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact testGamma_anti _ _ (by decide)

theorem testEuclidGam_anti (i j : Fin 3) (hij : i ≠ j) :
    testEuclidGam i * testEuclidGam j + testEuclidGam j * testEuclidGam i = 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact testGamma_anti _ _ (by decide)

theorem testEuclidGam_sq (i : Fin 3) :
    testEuclidGam i * testEuclidGam i = (1 : ℝ) • (1 : TestM) := by
  have h : ∀ k : Fin 4, testMetric k = 1 → testGamma k * testGamma k = (1 : ℝ) • (1 : TestM) := by
    intro k hk
    have hc := testGamma_clifford k k
    simp only [↓reduceIte, hk] at hc
    have h2 : (2 : ℝ) • (testGamma k * testGamma k) = (2 : ℝ) • ((1 : ℝ) • (1 : TestM)) := by
      rw [two_smul, hc, one_smul, mul_one]
    exact smul_right_injective TestM (two_ne_zero : (2 : ℝ) ≠ 0) h2
  fin_cases i
  · exact h 0 rfl
  · exact h 2 rfl
  · exact h 3 rfl

/-- Spin-½ algebra in a concrete frame: `[J₀, J₁] = -J₂` and `Σ Jₗ² = -3/4`. -/
example :
    let J := schwingerSpinGenerator testEuclidGam
    J 0 * J 1 - J 1 * J 0 = (-1 : ℝ) • J 2 ∧
      J 0 * J 0 + J 1 * J 1 + J 2 * J 2 = (-(3 / 4) : ℝ) • (1 : TestM) := by
  have h := schwinger_spin_generator_algebra testEuclidGam 1 testEuclidGam_anti
    testEuclidGam_sq (by norm_num)
  exact ⟨h.1, h.2.2.2⟩

/-- Outgoing Breit momentum. -/
noncomputable def testBreitP : TestM := testVec ![5 / 4, 3 / 4, 0, 0]

/-- Incoming Breit momentum. -/
noncomputable def testBreitQ : TestM := testVec ![5 / 4, -(3 / 4), 0, 0]

/-- On-shell map `X ↦ Π' X Π` of the Breit witness. -/
noncomputable def testBreitOnShell : TestM →ₗ[ℝ] TestM :=
  LinearMap.mulLeft ℝ ((1 / 2 : ℝ) • (1 + testBreitP)) ∘ₗ
    LinearMap.mulRight ℝ ((1 / 2 : ℝ) • (1 + testBreitQ))

theorem testBreitOnShell_apply (X : TestM) :
    testBreitOnShell X = (1 / 2 : ℝ) • (1 + testBreitP) * X * ((1 / 2 : ℝ) • (1 + testBreitQ)) := by
  rw [testBreitOnShell, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    mul_assoc]

theorem testBreitP_sq : testBreitP * testBreitP = (1 : TestM) := by
  rw [testBreitP, testVec_sq]
  simp [Fin.sum_univ_four, testMetric, testMetricZ]
  norm_num

theorem testBreitQ_sq : testBreitQ * testBreitQ = (1 : TestM) := by
  rw [testBreitQ, testVec_sq]
  simp [Fin.sum_univ_four, testMetric, testMetricZ]
  norm_num

theorem testBreit_onP (X : TestM) :
    testBreitOnShell (testBreitP * X) = (1 : ℝ) • testBreitOnShell X := by
  rw [testBreitOnShell_apply, testBreitOnShell_apply, one_smul]
  have h : (1 / 2 : ℝ) • (1 + testBreitP) * testBreitP = (1 / 2 : ℝ) • (1 + testBreitP) := by
    rw [smul_mul_assoc, add_mul, one_mul, testBreitP_sq, add_comm]
  rw [← mul_assoc ((1 / 2 : ℝ) • (1 + testBreitP)), h]

theorem testBreit_onQ (X : TestM) :
    testBreitOnShell (X * testBreitQ) = (1 : ℝ) • testBreitOnShell X := by
  rw [testBreitOnShell_apply, testBreitOnShell_apply, one_smul]
  have h : testBreitQ * ((1 / 2 : ℝ) • (1 + testBreitQ)) = (1 / 2 : ℝ) • (1 + testBreitQ) := by
    rw [mul_smul_comm, mul_add, mul_one, testBreitQ_sq, add_comm]
  rw [← mul_assoc _ X testBreitQ, mul_assoc _ testBreitQ, h]

theorem testBreit_slash (a : Fin 3 → ℝ) :
    schwingerSpatialSlash testBreitGam a = testVec ![0, a 0, a 1, a 2] := by
  simp [schwingerSpatialSlash, testVec, testBreitGam, Fin.sum_univ_three, Fin.sum_univ_four]

/-- Static vector-potential direction `a = (0, 1, 0)` and transfer `q = (3/2, 0, 0)`. -/
def testBreitA : Fin 3 → ℝ := ![0, 1, 0]
noncomputable def testBreitQv : Fin 3 → ℝ := ![3 / 2, 0, 0]

theorem testBreit_GP :
    schwingerSpatialSlash testBreitGam testBreitA * testBreitP +
        testBreitP * schwingerSpatialSlash testBreitGam testBreitA = (2 * 0 : ℝ) • (1 : TestM) := by
  rw [testBreit_slash, testBreitP, testVec_anti_vec]
  congr 2
  simp [Fin.sum_univ_four, testBreitA, testMetric, testMetricZ]

theorem testBreit_GQ :
    schwingerSpatialSlash testBreitGam testBreitA * testBreitQ +
        testBreitQ * schwingerSpatialSlash testBreitGam testBreitA = (2 * 0 : ℝ) • (1 : TestM) := by
  rw [testBreit_slash, testBreitQ, testVec_anti_vec]
  congr 2
  simp [Fin.sum_univ_four, testBreitA, testMetric, testMetricZ]

theorem testBreit_static : testBreitP - testBreitQ = schwingerSpatialSlash testBreitGam testBreitQv := by
  rw [testBreit_slash, testBreitP, testBreitQ, testVec, testVec, testVec, ← Finset.sum_sub_distrib]
  simp [Fin.sum_univ_four, testBreitQv, ← sub_smul]
  norm_num

/-- Explicit on-shell matrix of `γ₂` (computed from the frame entries). -/
theorem testBreit_vector_matrix :
    testBreitOnShell (schwingerSpatialSlash testBreitGam testBreitA) =
      !![-27 / 32, 0, -9 / 32, 0; 0, 27 / 32, 0, 9 / 32; -9 / 32, 0, -3 / 32, 0;
        0, 9 / 32, 0, 3 / 32] := by
  rw [testBreitOnShell_apply, testBreit_slash]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testBreitP, testBreitQ, testVec, testBreitA, testGamma, testGammaZ, Fin.sum_univ_four,
      Matrix.mul_apply, Matrix.one_apply] <;> norm_num

/-- Explicit on-shell matrix of the spin operator coupled to `q × a`. -/
theorem testBreit_spin_matrix :
    testBreitOnShell (schwingerSpinField testBreitGam (testBreitQv ⨯₃ testBreitA)) =
      !![-27 / 32, 0, -9 / 32, 0; 0, 27 / 32, 0, 9 / 32; -9 / 32, 0, -3 / 32, 0;
        0, 9 / 32, 0, 3 / 32] := by
  rw [testBreitOnShell_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testBreitP, testBreitQ, testVec, testBreitA, testBreitQv, testGamma, testGammaZ,
      schwingerSpinField, schwingerSpinGenerator, testBreitGam, cross_apply, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.mul_apply, Matrix.one_apply] <;> norm_num

theorem testBreit_spin_nonzero :
    testBreitOnShell (schwingerSpinField testBreitGam (testBreitQv ⨯₃ testBreitA)) ≠ 0 := by
  rw [testBreit_spin_matrix]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- Known answer (Dirac, tree level): with `F₁ = 1`, `F₂ = 0` the static
coupling is `(2/2m) (q × a)·J`, from explicit matrices; the theorem returns
`g = 2`. -/
example : (2 : ℝ) = 2 * (1 + 0) := by
  have hMag : testBreitOnShell ((1 : ℝ) • schwingerSpatialSlash testBreitGam testBreitA +
      ((0 : ℝ) / 1) • schwingerPauliStructure testBreitP testBreitQ
        (schwingerSpatialSlash testBreitGam testBreitA)) =
      ((2 : ℝ) / (2 * 1)) • testBreitOnShell
        (schwingerSpinField testBreitGam (testBreitQv ⨯₃ testBreitA)) := by
    rw [zero_div, zero_smul, add_zero, one_smul, testBreit_vector_matrix, testBreit_spin_matrix]
    norm_num
  exact (schwinger_breit_magnetic_coupling testBreitOnShell testBreitP testBreitQ testBreitGam
    testBreitA testBreitQv 1 0 0 1 0 2 one_ne_zero testBreitGam_anti testBreit_onP testBreit_onQ
    testBreit_GP testBreit_GQ testBreit_static (by norm_num) testBreit_spin_nonzero hMag).2

/-- Non-vacuity at one loop: for any `F₁`, `F₂` the coupling with
`g = 2(F₁ + F₂)` holds in the Breit witness, and the theorem returns it. -/
example (F₁ F₂ : ℝ) :
    testBreitOnShell (F₁ • schwingerSpatialSlash testBreitGam testBreitA +
        (F₂ / 1) • schwingerPauliStructure testBreitP testBreitQ
          (schwingerSpatialSlash testBreitGam testBreitA)) =
      ((F₁ + F₂) / 1) • testBreitOnShell
        (schwingerSpinField testBreitGam (testBreitQv ⨯₃ testBreitA)) := by
  have hPauli : schwingerPauliStructure testBreitP testBreitQ
      (schwingerSpatialSlash testBreitGam testBreitA) =
      (-(1 / 4) : ℝ) • (schwingerSpatialSlash testBreitGam testBreitA *
        schwingerSpatialSlash testBreitGam testBreitQv - schwingerSpatialSlash testBreitGam
          testBreitQv * schwingerSpatialSlash testBreitGam testBreitA) := by
    rw [schwingerPauliStructure, testBreit_static]
  have hC := schwinger_spatial_commutator_cross testBreitGam testBreitA testBreitQv
    testBreitGam_anti
  have hCross : testBreitA ⨯₃ testBreitQv = -(testBreitQv ⨯₃ testBreitA) :=
    (neg_cross _ _).symm
  have hNeg : schwingerSpinField testBreitGam (-(testBreitQv ⨯₃ testBreitA)) =
      -schwingerSpinField testBreitGam (testBreitQv ⨯₃ testBreitA) := by
    simp [schwingerSpinField, Finset.sum_neg_distrib]
  rw [hPauli, hC, hCross, hNeg, smul_neg]
  simp only [map_add, map_smul, map_neg]
  rw [testBreit_vector_matrix, testBreit_spin_matrix]
  module

end Coelestis.QuantumFieldTheory
