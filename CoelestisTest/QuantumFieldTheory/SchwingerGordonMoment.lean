import Coelestis.QuantumFieldTheory.SchwingerGordonMoment
import Coelestis.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Tests for `SchwingerGordonMoment`, using a real four-dimensional (Majorana-type)
Clifford frame `γ₀ = σz⊗1`, `γ₁ = J⊗1`, `γ₂ = σx⊗σz`, `γ₃ = σx⊗σx` with metric
`(1, -1, 1, 1)`, where `J = [[0,-1],[1,0]]`. Momenta lie in the `(γ₀, γ₁)` plane, so
`p'·p = c₀` with `c₀ = cosh χ`. The on-shell map is the projector sandwich
`X ↦ Π' X Π`, with `Π' = (1 + p̸')/2` and `Π = (1 + p̸)/2` at unit mass.

The Gordon identity and the spin-coupling theorem are instantiated with
`p' = (c₀, √(c₀²-1))`, `p = (1, 0)` and `k = (0, 1, 1, 0)`. The convective
structure `ū u` and the spin structure are shown to be linearly independent
from explicit matrix entries. This module also provides the frame used by
the end-to-end witness of the QF-03 assembly.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Matrix algebra of the test frame. -/
abbrev TestM := Matrix (Fin 4) (Fin 4) ℝ

/-- Integer gamma matrices of the test frame. -/
def testGammaZ : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]

/-- Integer metric of the test frame. -/
def testMetricZ : Fin 4 → ℤ := ![1, -1, 1, 1]

theorem testGammaZ_clifford : ∀ i j, testGammaZ i * testGammaZ j + testGammaZ j * testGammaZ i =
    (2 * (if i = j then testMetricZ i else 0)) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

/-- Metric of the test frame. -/
def testMetric (i : Fin 4) : ℝ := (testMetricZ i : ℝ)

/-- Real gamma matrices of the test frame. -/
def testGamma (i : Fin 4) : TestM := (Int.castRingHom ℝ).mapMatrix (testGammaZ i)

theorem testGamma_clifford (i j : Fin 4) :
    testGamma i * testGamma j + testGamma j * testGamma i =
      (2 * (if i = j then testMetric i else 0)) • (1 : TestM) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (testGammaZ_clifford i j)
  rw [map_add, map_mul, map_mul, map_zsmul, map_one] at h
  rw [testGamma, testGamma, h, ← Int.cast_smul_eq_zsmul ℝ]
  congr 1
  split_ifs <;> simp [testMetric, testMetricZ]

theorem testMetric_sq (i : Fin 4) : testMetric i * testMetric i = 1 := by
  fin_cases i <;> simp [testMetric, testMetricZ]

/-- Slashed vector with frame components `x`. -/
def testVec (x : Fin 4 → ℝ) : TestM := ∑ j, x j • testGamma j

theorem testVec_anti_gamma (x : Fin 4 → ℝ) (i : Fin 4) :
    testGamma i * testVec x + testVec x * testGamma i =
      (2 * (testMetric i * x i)) • (1 : TestM) := by
  have h : testGamma i * testVec x + testVec x * testGamma i =
      ∑ j, x j • (testGamma i * testGamma j + testGamma j * testGamma i) := by
    simp only [testVec, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, smul_add]
  rw [h, Finset.sum_eq_single i (fun j _ hji => by
      rw [testGamma_clifford, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hji))]; simp) (by simp)]
  rw [testGamma_clifford, ite_eq_left_of_eq_true _ _ (eq_true rfl), smul_smul]
  congr 1
  ring

theorem testVec_coord (x : Fin 4 → ℝ) :
    ∑ i, (testMetric i * (testMetric i * x i)) • testGamma i = testVec x := by
  unfold testVec
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, testMetric_sq, one_mul]

theorem testVec_anti_vec (x y : Fin 4 → ℝ) :
    testVec x * testVec y + testVec y * testVec x =
      (2 * ∑ i, testMetric i * x i * y i) • (1 : TestM) := by
  have h : testVec x * testVec y + testVec y * testVec x =
      ∑ i, x i • (testGamma i * testVec y + testVec y * testGamma i) := by
    conv_lhs => rw [testVec]
    conv_lhs => rw [show testVec y * ∑ j, x j • testGamma j =
      ∑ j, x j • (testVec y * testGamma j) by
        rw [Finset.mul_sum]; simp only [mul_smul_comm]]
    simp only [Finset.sum_mul, smul_mul_assoc, ← Finset.sum_add_distrib, smul_add]
  rw [h]
  simp only [testVec_anti_gamma, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem testUnit :
    qedGammaSandwich testMetric testGamma 1 = (4 : ℝ) • (1 : TestM) := by
  unfold qedGammaSandwich
  have hSq (i : Fin 4) : testMetric i • (testGamma i * 1 * testGamma i) = (1 : TestM) := by
    have h := testGamma_clifford i i
    simp only [↓reduceIte] at h
    have h2 : testGamma i * testGamma i = testMetric i • (1 : TestM) := by
      have : (2 : ℝ) • (testGamma i * testGamma i) = (2 : ℝ) • (testMetric i • (1 : TestM)) := by
        rw [two_smul, h, smul_smul]
      exact smul_right_injective _ (two_ne_zero) this
    rw [mul_one, h2, smul_smul, testMetric_sq, one_smul]
  simp only [hSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul (R := ℝ) 4 (1 : TestM)).symm

/-- Energy component of the outgoing momentum at transfer `t` (unit mass). -/
noncomputable def testC0 (t : ℝ) : ℝ := 1 + t / 2

/-- Spatial component of the outgoing momentum at transfer `t` (unit mass). -/
noncomputable def testC2 (t : ℝ) : ℝ := Real.sqrt (testC0 t ^ 2 - 1)

theorem testC2_sq (t : ℝ) (ht : 0 ≤ t) : testC2 t ^ 2 = testC0 t ^ 2 - 1 := by
  unfold testC2 testC0
  rw [Real.sq_sqrt]
  nlinarith

theorem testC2_pos (t : ℝ) (ht : 0 < t) : 0 < testC2 t := by
  unfold testC2 testC0
  apply Real.sqrt_pos.mpr
  nlinarith

/-- Frame components of `p'`, `p` and `k`. -/
noncomputable def testPx (t : ℝ) : Fin 4 → ℝ := ![testC0 t, testC2 t, 0, 0]
def testQx : Fin 4 → ℝ := ![1, 0, 0, 0]
def testGx : Fin 4 → ℝ := ![0, 1, 1, 0]

/-- Outgoing projector `(1 + p̸')/2`. -/
noncomputable def testOut (t : ℝ) : TestM := (1 / 2 : ℝ) • (1 + testVec (testPx t))

/-- Incoming projector `(1 + p̸)/2`. -/
noncomputable def testIn : TestM := (1 / 2 : ℝ) • (1 + testVec testQx)

/-- On-shell matrix element `X ↦ Π' X Π`. -/
noncomputable def testOnShell (t : ℝ) : TestM →ₗ[ℝ] TestM :=
  LinearMap.mulLeft ℝ (testOut t) ∘ₗ LinearMap.mulRight ℝ testIn

theorem testOnShell_apply (t : ℝ) (X : TestM) :
    testOnShell t X = testOut t * X * testIn := by
  rw [testOnShell, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    mul_assoc]

theorem testVec_sq (x : Fin 4 → ℝ) :
    testVec x * testVec x = (∑ i, testMetric i * x i * x i) • (1 : TestM) := by
  have h := testVec_anti_vec x x
  rw [← two_smul ℝ (testVec x * testVec x), mul_smul] at h
  exact smul_right_injective _ two_ne_zero h

theorem testP_sq (t : ℝ) (ht : 0 ≤ t) :
    testVec (testPx t) * testVec (testPx t) = (1 : ℝ) • (1 : TestM) := by
  rw [testVec_sq]
  congr 1
  simp [Fin.sum_univ_four, testPx, testMetric, testMetricZ]
  nlinarith [testC2_sq t ht]

theorem testQ_sq : testVec testQx * testVec testQx = (1 : ℝ) • (1 : TestM) := by
  rw [testVec_sq]
  congr 1
  simp [Fin.sum_univ_four, testQx, testMetric, testMetricZ]

theorem testOnShell_P (t : ℝ) (ht : 0 ≤ t) (X : TestM) :
    testOnShell t (testVec (testPx t) * X) = (1 : ℝ) • testOnShell t X := by
  rw [testOnShell_apply, testOnShell_apply, one_smul]
  have h : testOut t * testVec (testPx t) = testOut t := by
    rw [testOut, smul_mul_assoc, add_mul, one_mul, testP_sq t ht, one_smul, add_comm]
  rw [← mul_assoc (testOut t), h]

theorem testOnShell_Q (t : ℝ) (X : TestM) :
    testOnShell t (X * testVec testQx) = (1 : ℝ) • testOnShell t X := by
  rw [testOnShell_apply, testOnShell_apply, one_smul]
  have h : testVec testQx * testIn = testIn := by
    rw [testIn, mul_smul_comm, mul_add, mul_one, testQ_sq, one_smul, add_comm]
  rw [mul_assoc, mul_assoc, h]
  simp only [mul_assoc]

theorem testGP (t : ℝ) :
    testVec testGx * testVec (testPx t) + testVec (testPx t) * testVec testGx =
      (2 * (-testC2 t)) • (1 : TestM) := by
  rw [testVec_anti_vec]
  congr 2
  simp [Fin.sum_univ_four, testPx, testGx, testMetric, testMetricZ]

theorem testGQ :
    testVec testGx * testVec testQx + testVec testQx * testVec testGx =
      (2 * (0 : ℝ)) • (1 : TestM) := by
  rw [testVec_anti_vec]
  congr 2
  simp [Fin.sum_univ_four, testQx, testGx, testMetric, testMetricZ]

theorem testPQ (t : ℝ) :
    testVec testQx * testVec (testPx t) + testVec (testPx t) * testVec testQx =
      (2 * testC0 t) • (1 : TestM) := by
  rw [testVec_anti_vec]
  congr 2
  simp [Fin.sum_univ_four, testPx, testQx, testMetric, testMetricZ]

/-- Explicit entries of the convective and vector structures. -/
theorem testOnShell_one_entries (t : ℝ) :
    testOnShell t 1 0 0 = (1 + testC0 t) / 2 ∧ testOnShell t 1 1 1 = (1 + testC0 t) / 2 := by
  rw [testOnShell_apply]
  constructor <;>
    simp [testOut, testIn, testVec, testPx, testQx, testGamma, testGammaZ, Fin.sum_univ_four,
      Matrix.mul_apply, Matrix.one_apply] <;> ring

theorem testOnShell_G_entries (t : ℝ) :
    testOnShell t (testVec testGx) 0 0 = -testC2 t ∧ testOnShell t (testVec testGx) 1 1 = 0 := by
  rw [testOnShell_apply]
  constructor <;>
    simp [testOut, testIn, testVec, testPx, testQx, testGx, testGamma, testGammaZ, Fin.sum_univ_four,
      Matrix.mul_apply, Matrix.one_apply] <;> ring

/-- The convective structure `ū u` and the vector structure `ū k̸ u` are independent. -/
theorem testIndep_one_G (t : ℝ) (ht : 0 < t) :
    LinearIndependent ℝ ![testOnShell t 1, testOnShell t (testVec testGx)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h00 := congrFun (congrFun hab 0) 0
  have h11 := congrFun (congrFun hab 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    (testOnShell_one_entries t).1, (testOnShell_one_entries t).2,
    (testOnShell_G_entries t).1, (testOnShell_G_entries t).2, mul_zero, add_zero] at h00 h11
  have hc0 : 0 < 1 + testC0 t := by unfold testC0; linarith
  have hc2 := testC2_pos t ht
  have ha : a = 0 := by
    have : a * ((1 + testC0 t) / 2) = 0 := h11
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  have : b * -testC2 t = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · linarith

/-- Known answer: the Gordon identity at unit mass,
`ū k̸ u = (k·(p+p')/2) ū u + ū iσq/2 u` with `k·(p+p')/2 = -c₂/2`. -/
theorem testGordon (t : ℝ) (ht : 0 ≤ t) :
    testOnShell t (testVec testGx) =
      (-testC2 t / 2) • testOnShell t 1 +
        testOnShell t (schwingerPauliStructure (testVec (testPx t)) (testVec testQx)
          (testVec testGx)) := by
  have h := schwinger_gordon_identity (testOnShell t) (testVec (testPx t)) (testVec testQx)
    (testVec testGx) 1 (-testC2 t) 0 (testOnShell_P t ht) (testOnShell_Q t) (testGP t) testGQ
  rw [one_smul] at h
  rw [h]
  congr 2
  ring

/-- The spin structure is independent of the convective one. -/
theorem testIndep_one_pauli (t : ℝ) (ht : 0 < t) :
    LinearIndependent ℝ ![testOnShell t 1, testOnShell t (schwingerPauliStructure
      (testVec (testPx t)) (testVec testQx) (testVec testGx))] := by
  have hG := testGordon t ht.le
  have hInd := LinearIndependent.pair_iff.mp (testIndep_one_G t ht)
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hPauli : testOnShell t (schwingerPauliStructure (testVec (testPx t)) (testVec testQx)
      (testVec testGx)) = testOnShell t (testVec testGx) - (-testC2 t / 2) • testOnShell t 1 := by
    rw [hG]; abel
  rw [hPauli] at hab
  have := hInd (a + b * (testC2 t / 2)) b (by rw [← hab]; module)
  obtain ⟨h1, h2⟩ := this
  subst h2
  exact ⟨by simpa using h1, rfl⟩

/-- Non-vacuity witness for the spin-coupling theorem: the vertex
`F₁ k̸ + F₂ iσq/2` (unit mass) has spin coefficient `F₁ + F₂`. -/
example (t F₁ F₂ : ℝ) (ht : 0 < t) :
    F₁ + F₂ = F₁ + F₂ ∧ F₁ * (-testC2 t + 0) / (2 * 1) = F₁ * (-testC2 t + 0) / (2 * 1) :=
  schwinger_spin_coupling_coefficient (testOnShell t) (testVec (testPx t)) (testVec testQx)
    (testVec testGx) 1 (-testC2 t) 0 F₁ F₂ (F₁ * (-testC2 t + 0) / (2 * 1)) (F₁ + F₂)
    one_ne_zero (testOnShell_P t ht.le) (testOnShell_Q t) (testGP t) testGQ
    (testIndep_one_pauli t ht) (by
      rw [map_add, map_smul, map_smul, testGordon t ht.le]
      module)

end Coelestis.QuantumFieldTheory
