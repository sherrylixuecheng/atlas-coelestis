import Coelestis.QuantumFieldTheory.SchwingerGFactorAssembly
import CoelestisTest.QuantumFieldTheory.SchwingerGordonMoment
import CoelestisTest.QuantumFieldTheory.SchwingerLoopNumerator

/-!
End-to-end non-vacuity witness for the QF-03 assemblies.

The witness uses the real Clifford frame of the Gordon test, unit mass, and the
spacelike family `p' = (1 + t/2, √((1+t/2)² - 1))`, `p = (1, 0)`, `k = (0, 1, 1, 0)`.
At every transfer `t > 0` and photon mass `λ > 0` it satisfies the whole input
bundle of `schwinger_anomalous_magnetic_moment` and `schwinger_g_factor`:
* the loop functionals are the signed cubatures with the untuned quadratic
  moment `s = 0`, and `E(1)` equal to QF-129's radial value `1/(32π²Δ_λ)` on the
  simplex (the denominator is clipped below by `min(1, λ²)/2`, which is
  inactive there, so the integrand is continuous);
* the loop integrals are the matching cubature combinations;
* the vertex `Λ` has both on-shell components, `ū γ^μ u` and `ū u`; the
  `γ^μ` part is finite because `λ > 0`;
* the form factors are read off through the Gordon identity.

The assembly theorems then apply, so the explicit Pauli form factor of this
family tends to `alpha/(2π)`.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coefficient of `ū γ^μ u` in the on-shell contracted numerator. -/
def testNumG (m d x y : ℝ) : ℝ :=
  -2 * (-(1 - y) * (1 - x) * (2 * d + m ^ 2) + (1 - y) * y * m ^ 2 + x * (1 - x) * m ^ 2 +
    x * y * m ^ 2) - 2 * m ^ 2

/-- Coefficient of `ū u` in the on-shell contracted numerator. -/
def testNum1 (m u v x y : ℝ) : ℝ :=
  -2 * ((1 - y) * (1 - x) * (2 * m * (u + v)) - (1 - y) * y * (2 * m * v) -
    x * (1 - x) * (2 * m * u)) + 4 * m * ((1 - 2 * x) * u + (1 - 2 * y) * v)

/-- On shell, the contracted numerator is a combination of `ū γ^μ u` and `ū u`. -/
theorem testNumerator_onShell (f : R →ₗ[ℝ] V) (P Q G : R) (m u v d x y : ℝ)
    (hP : ∀ X : R, f (P * X) = m • f X)
    (hQ : ∀ X : R, f (X * Q) = m • f X)
    (hPG : G * P + P * G = (2 * u) • (1 : R))
    (hQG : G * Q + Q * G = (2 * v) • (1 : R))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : R)) :
    f (schwingerContractedNumerator P Q G u v m x y) =
      testNumG m d x y • f G + testNum1 m u v x y • f 1 := by
  have hrP : f P = m • f (1 : R) := by simpa using hP 1
  have hgP : G * P = (2 * u) • (1 : R) - P * G := eq_sub_of_add_eq hPG
  have hQg : Q * G = (2 * v) • (1 : R) - G * Q := eq_sub_of_add_eq' hQG
  have hQP : Q * P = (2 * d) • (1 : R) - P * Q := eq_sub_of_add_eq hPQ
  have hfPP : f (P * G * P) = (2 * m * u) • f 1 - m ^ 2 • f G := by
    rw [mul_assoc, hP, hgP, map_sub, map_smul, hP]
    module
  have hfPQ : f (P * G * Q) = m ^ 2 • f G := by
    rw [hQ, hP, smul_smul, pow_two]
  have hfQQ : f (Q * G * Q) = (2 * m * v) • f 1 - m ^ 2 • f G := by
    rw [hQ, hQg, map_sub, map_smul, hQ]
    module
  have hfQP : f (Q * G * P) =
      (2 * m * (u + v)) • f 1 - (2 * d + m ^ 2) • f G := by
    rw [hQg, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hQP, mul_sub,
      mul_smul_comm, mul_one, ← mul_assoc, map_sub, map_sub, map_smul, map_smul,
      hQ, hgP, map_sub, map_smul, hP, hrP]
    module
  simp only [schwingerContractedNumerator, map_add, map_sub, map_smul, sub_mul,
    mul_sub, smul_mul_assoc, mul_smul_comm, hfPP, hfPQ, hfQQ, hfQP, testNumG, testNum1]
  module

/-! ### The spacelike family -/

/-- Kinematic point of the family at transfer `t`. -/
theorem testKin (t : ℝ) (ht : 0 < t) :
    SchwingerOnShellKinematics testMetric testGamma (testOnShell t) (testVec (testPx t))
      (testVec testQx) (testVec testGx) (fun i => testMetric i * testPx t i)
      (fun i => testMetric i * testQx i) (fun i => testMetric i * testGx i)
      (-testC2 t) 0 (testC0 t) 1 t where
  hMetricSq := testMetric_sq
  hUnit := testUnit
  hP i := testVec_anti_gamma _ i
  hQ i := testVec_anti_gamma _ i
  hG i := testVec_anti_gamma _ i
  hPc := testVec_coord _
  hQc := testVec_coord _
  hGc := testVec_coord _
  hGP := testGP t
  hGQ := testGQ
  hPQ := testPQ t
  hOnP := testOnShell_P t ht.le
  hOnQ := testOnShell_Q t
  hTransfer := by unfold testC0; ring

/-- Lower bound of the unit-mass denominator on the Feynman-parameter simplex. -/
noncomputable def testFloor (lam : ℝ) : ℝ := min 1 (lam ^ 2) / 2

theorem testFloor_pos (lam : ℝ) (hlam : 0 < lam) : 0 < testFloor lam := by
  unfold testFloor
  have : 0 < min 1 (lam ^ 2) := lt_min one_pos (by positivity)
  linarith

theorem testFloor_le (t lam x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) : testFloor lam ≤ schwingerVertexDenominator 1 t lam x y := by
  unfold testFloor schwingerVertexDenominator
  set μ := min 1 (lam ^ 2) with hμ
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμl : μ ≤ lam ^ 2 := min_le_right _ _
  have hμ0 : 0 ≤ μ := le_min zero_le_one (sq_nonneg lam)
  have hxyt : 0 ≤ x * y * t := mul_nonneg (mul_nonneg hx hy) ht
  have hw : 0 ≤ 1 - x - y := by linarith
  nlinarith [sq_nonneg (x + y - μ / 2), mul_nonneg hw (sub_nonneg.mpr hμl),
    mul_nonneg hμ0 (sub_nonneg.mpr hμ1)]

/-- QF-129 radial value of the loop normalization, with the denominator
clipped from below by `testFloor lam` (inactive on the simplex). -/
noncomputable def testNorm (t lam x y : ℝ) : ℝ :=
  1 / (32 * Real.pi ^ 2 * max (schwingerVertexDenominator 1 t lam x y) (testFloor lam))

theorem testNorm_cont (t lam : ℝ) (hlam : 0 < lam) :
    Continuous fun p : ℝ × ℝ => testNorm t lam p.1 p.2 := by
  have hΔ : Continuous fun p : ℝ × ℝ => schwingerVertexDenominator 1 t lam p.1 p.2 := by
    unfold schwingerVertexDenominator
    fun_prop
  have hD : Continuous fun p : ℝ × ℝ =>
      32 * Real.pi ^ 2 * max (schwingerVertexDenominator 1 t lam p.1 p.2) (testFloor lam) :=
    continuous_const.mul (hΔ.max continuous_const)
  show Continuous fun p : ℝ × ℝ =>
    1 / (32 * Real.pi ^ 2 * max (schwingerVertexDenominator 1 t lam p.1 p.2) (testFloor lam))
  refine continuous_const.div hD fun p => ?_
  have h1 := testFloor_pos lam hlam
  have h2 := le_max_right (schwingerVertexDenominator 1 t lam p.1 p.2) (testFloor lam)
  have hπ : 0 < 32 * Real.pi ^ 2 := by positivity
  exact (mul_pos hπ (lt_of_lt_of_le h1 h2)).ne'

/-- Loop functionals of the family: the untuned quadratic moment `s = 0`. -/
noncomputable def testLoopE (t lam x y : ℝ) : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ :=
  testCubature testMetric (testNorm t lam x y) 0

/-- Loop integrals of the family. -/
noncomputable def testLoopJ (t lam x y : ℝ) : TestM :=
  testCubatureVec testMetric (testNorm t lam x y) 0
    (fun k => testOnShell t (schwingerLoopNumerator testMetric testGamma (testVec (testPx t))
      (testVec testQx) (testVec testGx) 1 x y k))

/-- Parameter integrand multiplying `ū γ^μ u`. -/
noncomputable def testIntG (t lam z x : ℝ) : ℝ :=
  testNorm t lam x (1 - z - x) * testNumG 1 (testC0 t) x (1 - z - x)

/-- Parameter integrand multiplying `ū u`. -/
noncomputable def testInt1 (t lam z x : ℝ) : ℝ :=
  testNorm t lam x (1 - z - x) * testNum1 1 (-testC2 t) 0 x (1 - z - x)

/-- Double parameter integral over the simplex. -/
noncomputable def testDouble (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), F z x

theorem testDouble_add (F H : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hH : Continuous (Function.uncurry H)) (a b : ℝ) :
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), (F z x * a + H z x * b)) =
      testDouble F * a + testDouble H * b := by
  have hFz : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  have hHz : ∀ z, Continuous (H z) := fun z => hH.comp (Continuous.prodMk_right z)
  have hInner : ∀ z, (∫ x in (0 : ℝ)..(1 - z), (F z x * a + H z x * b)) =
      (∫ x in (0 : ℝ)..(1 - z), F z x) * a + (∫ x in (0 : ℝ)..(1 - z), H z x) * b := by
    intro z
    have hiF : IntervalIntegrable (fun x => F z x * a) MeasureTheory.volume 0 (1 - z) :=
      ((hFz z).mul continuous_const).intervalIntegrable _ _
    have hiH : IntervalIntegrable (fun x => H z x * b) MeasureTheory.volume 0 (1 - z) :=
      ((hHz z).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hiF hiH,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hOF : Continuous fun z => ∫ x in (0 : ℝ)..(1 - z), F z x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF (by fun_prop)
  have hOH : Continuous fun z => ∫ x in (0 : ℝ)..(1 - z), H z x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH (by fun_prop)
  simp_rw [hInner]
  have hiF : IntervalIntegrable (fun z => (∫ x in (0 : ℝ)..(1 - z), F z x) * a)
      MeasureTheory.volume 0 1 := (hOF.mul continuous_const).intervalIntegrable _ _
  have hiH : IntervalIntegrable (fun z => (∫ x in (0 : ℝ)..(1 - z), H z x) * b)
      MeasureTheory.volume 0 1 := (hOH.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hiF hiH,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rfl

theorem testIntG_cont (t lam : ℝ) (hlam : 0 < lam) : Continuous (Function.uncurry (testIntG t lam)) := by
  have hN := testNorm_cont t lam hlam
  have hN' : Continuous fun p : ℝ × ℝ => testNorm t lam p.2 (1 - p.1 - p.2) :=
    hN.comp (f := fun p : ℝ × ℝ => (p.2, 1 - p.1 - p.2)) (by fun_prop)
  have hM : Continuous fun p : ℝ × ℝ => testNumG 1 (testC0 t) p.2 (1 - p.1 - p.2) := by
    unfold testNumG
    fun_prop
  exact hN'.mul hM

theorem testInt1_cont (t lam : ℝ) (hlam : 0 < lam) : Continuous (Function.uncurry (testInt1 t lam)) := by
  have hN := testNorm_cont t lam hlam
  have hN' : Continuous fun p : ℝ × ℝ => testNorm t lam p.2 (1 - p.1 - p.2) :=
    hN.comp (f := fun p : ℝ × ℝ => (p.2, 1 - p.1 - p.2)) (by fun_prop)
  have hM : Continuous fun p : ℝ × ℝ => testNum1 1 (-testC2 t) 0 p.2 (1 - p.1 - p.2) := by
    unfold testNum1
    fun_prop
  exact hN'.mul hM

/-- Coefficient of `ū γ^μ u` in the vertex. -/
noncomputable def testVertexCoeffG (alpha t lam : ℝ) : ℝ :=
  -(8 * Real.pi * alpha) * testDouble (testIntG t lam)

/-- Coefficient of `ū u` in the vertex. -/
noncomputable def testVertexCoeff (alpha t lam : ℝ) : ℝ :=
  -(8 * Real.pi * alpha) * testDouble (testInt1 t lam)

/-- The one-loop vertex of the family, with both on-shell components. -/
noncomputable def testVertex (alpha t lam : ℝ) : TestM :=
  testVertexCoeffG alpha t lam • testOnShell t (testVec testGx) +
    testVertexCoeff alpha t lam • testOnShell t 1

theorem testLoopJ_eq (t lam x y : ℝ) (ht : 0 < t) :
    testLoopJ t lam x y =
      (testNorm t lam x y * testNumG 1 (testC0 t) x y) • testOnShell t (testVec testGx) +
        (testNorm t lam x y * testNum1 1 (-testC2 t) 0 x y) • testOnShell t 1 := by
  have hK := testKin t ht
  have h := schwinger_loop_numerator_integral testMetric testGamma (testOnShell t)
    (testVec (testPx t)) (testVec testQx) (testVec testGx) _ _ _ (-testC2 t) 0 1 x y
    0 (testLoopE t lam x y) (testLoopJ t lam x y) hK.hMetricSq hK.hUnit hK.hP hK.hQ
    hK.hG hK.hPc hK.hQc hK.hGc hK.hGP hK.hGQ (testCubature_odd _ _ _)
    (testCubature_even _ _ _) (testCubatureVec_weak _ _ _ _)
  rw [h, testLoopE, testCubature_one, testNumerator_onShell (testOnShell t) _ _ _ 1 (-testC2 t) 0
    (testC0 t) x y hK.hOnP hK.hOnQ hK.hGP hK.hGQ hK.hPQ]
  module

theorem testSupplied (alpha t lam : ℝ) (ht : 0 < t) (hlam : 0 < lam) :
    SchwingerSuppliedVertex testMetric testGamma (testOnShell t) (testVec (testPx t))
      (testVec testQx) (testVec testGx) 1 t lam alpha (testLoopE t lam) (fun _ _ => 0)
      (testLoopJ t lam) (testVertex alpha t lam) where
  hOdd x y := testCubature_odd _ _ _
  hEven x y := testCubature_even _ _ _
  hRadial x y hx hy hxy := by
    have hle := testFloor_le t lam x y ht.le hx hy hxy
    rw [testLoopE, testCubature_one, testNorm, max_eq_left hle]
    exact schwinger_radial_loop_limit (lt_of_lt_of_le (testFloor_pos lam hlam) hle)
  hLoop x y := testCubatureVec_weak _ _ _ _
  hParam φ := by
    have hJ : ∀ z x, φ (testLoopJ t lam x (1 - z - x)) =
        testIntG t lam z x * φ (testOnShell t (testVec testGx)) +
          testInt1 t lam z x * φ (testOnShell t 1) := by
      intro z x
      rw [testLoopJ_eq _ _ _ _ ht, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rfl
    simp_rw [hJ]
    rw [testDouble_add _ _ (testIntG_cont t lam hlam) (testInt1_cont t lam hlam),
      testVertex, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, testVertexCoeffG,
      testVertexCoeff]
    ring

/-- Gordon form of the convective structure: `ū u = (2/c₂)(ū iσq/2 u - ū k̸ u)`. -/
theorem testOne_eq (t : ℝ) (ht : 0 < t) :
    testOnShell t 1 =
      (2 / testC2 t) • testOnShell t (schwingerPauliStructure (testVec (testPx t))
        (testVec testQx) (testVec testGx)) - (2 / testC2 t) • testOnShell t (testVec testGx) := by
  have hc := (testC2_pos t ht).ne'
  have h2 : (testC2 t / 2) • testOnShell t 1 =
      testOnShell t (schwingerPauliStructure (testVec (testPx t)) (testVec testQx)
        (testVec testGx)) - testOnShell t (testVec testGx) := by
    rw [testGordon t ht.le]
    module
  calc testOnShell t 1 = (2 / testC2 t) • ((testC2 t / 2) • testOnShell t 1) := by
        rw [smul_smul, show 2 / testC2 t * (testC2 t / 2) = 1 by field_simp, one_smul]
    _ = _ := by rw [h2, smul_sub]

/-- Pauli form factor of the family. -/
noncomputable def testF2 (alpha t lam : ℝ) : ℝ := testVertexCoeff alpha t lam * (2 / testC2 t)

/-- Unrenormalized loop part of the Dirac form factor of the family. -/
noncomputable def testF1loop (alpha t lam : ℝ) : ℝ :=
  testVertexCoeffG alpha t lam - testVertexCoeff alpha t lam * (2 / testC2 t)

theorem testIndep_G_pauli (t : ℝ) (ht : 0 < t) :
    LinearIndependent ℝ ![testOnShell t (testVec testGx), testOnShell t (schwingerPauliStructure
      (testVec (testPx t)) (testVec testQx) (testVec testGx))] := by
  have hInd := LinearIndependent.pair_iff.mp (testIndep_one_G t ht)
  have hc := testC2_pos t ht
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hPauli : testOnShell t (schwingerPauliStructure (testVec (testPx t)) (testVec testQx)
      (testVec testGx)) = testOnShell t (testVec testGx) + (testC2 t / 2) • testOnShell t 1 := by
    rw [testGordon t ht.le]; module
  rw [hPauli] at hab
  obtain ⟨h1, h2⟩ := hInd (b * (testC2 t / 2)) (a + b) (by rw [← hab]; module)
  have hb : b = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · linarith
  subst hb
  exact ⟨by simpa using h2, rfl⟩

/-- End-to-end instantiation: the whole input bundle holds along the family
with photon mass `lam > 0` and the untuned quadratic moment `s = 0`. The
assemblies give, for its explicit Pauli form factor, photon-mass removal at
fixed transfer, the joint limit `alpha/(2π)`, and `(g-2)/2 → alpha/(2π)`. -/
theorem testEndToEnd (alpha : ℝ) :
    (∀ t, 0 < t → Tendsto (testF2 alpha t) (𝓝[>] 0)
      (𝓝 (schwingerPauliTransferIntegral alpha 1 t))) ∧
    Tendsto (fun p : ℝ × ℝ => testF2 alpha p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (alpha / (2 * Real.pi))) ∧
    Tendsto (fun p : ℝ × ℝ => (2 * (1 + testF2 alpha p.1 p.2) - 2) / 2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (alpha / (2 * Real.pi))) := by
  have hForm : ∀ t, 0 < t → ∀ lam, 0 < lam → testVertex alpha t lam =
      testF1loop alpha t lam • testOnShell t (testVec testGx) +
        (testF2 alpha t lam / 1) • testOnShell t (schwingerPauliStructure (testVec (testPx t))
          (testVec testQx) (testVec testGx)) := by
    intro t ht lam _
    rw [testVertex, testOne_eq t ht, testF2, testF1loop, div_one]
    module
  have hSpin : ∀ t, 0 < t → ∀ lam, 0 < lam →
      testOnShell t ((fun _ _ => (1 : ℝ)) t lam • testVec testGx + (testF2 alpha t lam / 1) •
        schwingerPauliStructure (testVec (testPx t)) (testVec testQx) (testVec testGx)) =
      (-testC2 t / 2) • testOnShell t 1 + ((1 + testF2 alpha t lam) / 1) •
        testOnShell t (schwingerPauliStructure (testVec (testPx t)) (testVec testQx)
          (testVec testGx)) := by
    intro t ht lam _
    rw [map_add, map_smul, map_smul, testGordon t ht.le]
    simp only [div_one]
    module
  have hVertex : ∀ t, 0 < t → ∀ lam, 0 < lam →
      ∃ (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → TestM),
        SchwingerSuppliedVertex testMetric testGamma (testOnShell t) (testVec (testPx t))
          (testVec testQx) (testVec testGx) 1 t lam alpha E s J (testVertex alpha t lam) :=
    fun t ht lam hlam => ⟨_, _, _, testSupplied alpha t lam ht hlam⟩
  have hOne : Tendsto (fun p : ℝ × ℝ => (fun _ _ => (1 : ℝ)) p.1 p.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 1) := tendsto_const_nhds
  have h := schwinger_g_factor testMetric testGamma 1 alpha one_pos testOnShell
    (fun t => testVec (testPx t)) (fun _ => testVec testQx) (fun _ => testVec testGx)
    (fun t i => testMetric i * testPx t i) (fun _ i => testMetric i * testQx i)
    (fun _ i => testMetric i * testGx i) (fun t => -testC2 t) (fun _ => 0) testC0
    (testVertex alpha) (testF1loop alpha) (testF2 alpha)
    (fun _ _ => 1) (fun t _ => -testC2 t / 2) (fun t lam => 1 + testF2 alpha t lam)
    testKin hVertex testIndep_G_pauli hForm testIndep_one_pauli hSpin hOne
  have hF2 := schwinger_anomalous_magnetic_moment testMetric testGamma 1 alpha one_pos
    testOnShell (fun t => testVec (testPx t)) (fun _ => testVec testQx) (fun _ => testVec testGx)
    (fun t i => testMetric i * testPx t i) (fun _ i => testMetric i * testQx i)
    (fun _ i => testMetric i * testGx i) (fun t => -testC2 t) (fun _ => 0) testC0
    (testVertex alpha) (testF1loop alpha) (testF2 alpha) (fun _ _ => 1) testKin hVertex
    testIndep_G_pauli hForm hOne
  exact ⟨hF2.1, hF2.2.2.1, h.2⟩

end Coelestis.QuantumFieldTheory
