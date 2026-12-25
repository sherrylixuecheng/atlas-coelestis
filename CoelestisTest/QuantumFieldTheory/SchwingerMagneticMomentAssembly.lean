import Coelestis.QuantumFieldTheory.SchwingerMagneticMomentAssembly
import CoelestisTest.QuantumFieldTheory.SchwingerChargeRenormalization
import CoelestisTest.QuantumFieldTheory.SchwingerBreitMagneticCoupling

/-!
Joint non-vacuity witness for `schwinger_magnetic_moment` (QF-03).

Both kinematic points use the real Clifford frame of the Gordon test
(metric `(1, -1, 1, 1)`) at unit mass.
* Vertex point: the spacelike family of the QF-03 end-to-end witness
  (`CoelestisTest.QuantumFieldTheory.SchwingerGFactorAssembly`), with its supplied
  vertex at untuned quadratic moment `s = 0`, its form factors `testF1loop`,
  `testF2`, and the forward limit `testF1loop_forward` proved in
  `CoelestisTest.QuantumFieldTheory.SchwingerChargeRenormalization`.
* Breit point at every `t > 0`: `p' = (c, w, 0, 0)` and `p = (c, -w, 0, 0)` with
  `c = √(1 + t/4)` and `w = √t/2`, so `p'² = p² = 1` and `2 p'·p = 2 + t`. The
  transfer `p' - p = 2w γ₁` is spatial for the triple `γ₁, γ₂, γ₃`. The static
  potential is `a̸ = γ₂`, with `a·p' = a·p = 0`. The on-shell map is
  `X ↦ Π' X Π` with `Π' = (1 + p̸')/2`, `Π = (1 + p̸)/2`.

The spin matrix element is nonzero from an explicit entry, `-w²/2`. The static
current with `g = 2(F₁ + F₂)` is derived from the Gordon identity and the
commutator identity. The theorem then applies with the renormalized
`F₁ = 1 + testF1loop - testF1Forward`.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology Matrix

namespace Coelestis.QuantumFieldTheory

/-- Energy component of the Breit momenta at transfer `t` (unit mass). -/
noncomputable def testBc (t : ℝ) : ℝ := Real.sqrt (1 + t / 4)

/-- Half the spatial transfer in the Breit frame. -/
noncomputable def testBw (t : ℝ) : ℝ := Real.sqrt t / 2

theorem testBc_sq (t : ℝ) (ht : 0 ≤ t) : testBc t ^ 2 = 1 + t / 4 := by
  unfold testBc
  rw [Real.sq_sqrt]
  linarith

theorem testBw_sq (t : ℝ) (ht : 0 ≤ t) : testBw t ^ 2 = t / 4 := by
  unfold testBw
  rw [div_pow, Real.sq_sqrt ht]
  norm_num

/-- Frame components of the Breit momenta. -/
noncomputable def testBPx (t : ℝ) : Fin 4 → ℝ := ![testBc t, testBw t, 0, 0]
noncomputable def testBQx (t : ℝ) : Fin 4 → ℝ := ![testBc t, -testBw t, 0, 0]

/-- Frame components of the static potential `a̸ = γ₂`. -/
def testBGx : Fin 4 → ℝ := ![0, testBreitA 0, testBreitA 1, testBreitA 2]

/-- Spatial transfer `q = (2w, 0, 0)` for the triple `γ₁, γ₂, γ₃`. -/
noncomputable def testBQv (t : ℝ) : Fin 3 → ℝ := ![2 * testBw t, 0, 0]

/-- On-shell map of the Breit point. -/
noncomputable def testBOnShell (t : ℝ) : TestM →ₗ[ℝ] TestM :=
  LinearMap.mulLeft ℝ ((1 / 2 : ℝ) • (1 + testVec (testBPx t))) ∘ₗ
    LinearMap.mulRight ℝ ((1 / 2 : ℝ) • (1 + testVec (testBQx t)))

theorem testBOnShell_apply (t : ℝ) (X : TestM) :
    testBOnShell t X = (1 / 2 : ℝ) • (1 + testVec (testBPx t)) * X *
      ((1 / 2 : ℝ) • (1 + testVec (testBQx t))) := by
  rw [testBOnShell, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    mul_assoc]

theorem testBP_sq (t : ℝ) (ht : 0 ≤ t) :
    testVec (testBPx t) * testVec (testBPx t) = (1 : TestM) := by
  rw [testVec_sq]
  have h : (∑ i, testMetric i * testBPx t i * testBPx t i) = 1 := by
    simp [Fin.sum_univ_four, testBPx, testMetric, testMetricZ]
    nlinarith [testBc_sq t ht, testBw_sq t ht]
  rw [h, one_smul]

theorem testBQ_sq (t : ℝ) (ht : 0 ≤ t) :
    testVec (testBQx t) * testVec (testBQx t) = (1 : TestM) := by
  rw [testVec_sq]
  have h : (∑ i, testMetric i * testBQx t i * testBQx t i) = 1 := by
    simp [Fin.sum_univ_four, testBQx, testMetric, testMetricZ]
    nlinarith [testBc_sq t ht, testBw_sq t ht]
  rw [h, one_smul]

theorem testB_onP (t : ℝ) (ht : 0 ≤ t) (X : TestM) :
    testBOnShell t (testVec (testBPx t) * X) = (1 : ℝ) • testBOnShell t X := by
  rw [testBOnShell_apply, testBOnShell_apply, one_smul]
  have h : (1 / 2 : ℝ) • (1 + testVec (testBPx t)) * testVec (testBPx t) =
      (1 / 2 : ℝ) • (1 + testVec (testBPx t)) := by
    rw [smul_mul_assoc, add_mul, one_mul, testBP_sq t ht, add_comm]
  rw [← mul_assoc ((1 / 2 : ℝ) • (1 + testVec (testBPx t))), h]

theorem testB_onQ (t : ℝ) (ht : 0 ≤ t) (X : TestM) :
    testBOnShell t (X * testVec (testBQx t)) = (1 : ℝ) • testBOnShell t X := by
  rw [testBOnShell_apply, testBOnShell_apply, one_smul]
  have h : testVec (testBQx t) * ((1 / 2 : ℝ) • (1 + testVec (testBQx t))) =
      (1 / 2 : ℝ) • (1 + testVec (testBQx t)) := by
    rw [mul_smul_comm, mul_add, mul_one, testBQ_sq t ht, add_comm]
  rw [← mul_assoc _ X (testVec (testBQx t)), mul_assoc _ (testVec (testBQx t)), h]

theorem testB_slash : schwingerSpatialSlash testBreitGam testBreitA = testVec testBGx :=
  testBreit_slash testBreitA

/-- The Breit point at transfer `t > 0`. -/
theorem testKinB (t : ℝ) (ht : 0 < t) :
    SchwingerOnShellKinematics testMetric testGamma (testBOnShell t) (testVec (testBPx t))
      (testVec (testBQx t)) (schwingerSpatialSlash testBreitGam testBreitA)
      (fun i => testMetric i * testBPx t i) (fun i => testMetric i * testBQx t i)
      (fun i => testMetric i * testBGx i) 0 0 (testBc t ^ 2 + testBw t ^ 2) 1 t where
  hMetricSq := testMetric_sq
  hUnit := testUnit
  hP i := testVec_anti_gamma _ i
  hQ i := testVec_anti_gamma _ i
  hG i := by rw [testB_slash]; exact testVec_anti_gamma _ i
  hPc := testVec_coord _
  hQc := testVec_coord _
  hGc := by rw [testB_slash]; exact testVec_coord _
  hGP := by
    rw [testB_slash, testVec_anti_vec]
    congr 2
    simp [Fin.sum_univ_four, testBPx, testBGx, testBreitA, testMetric, testMetricZ]
  hGQ := by
    rw [testB_slash, testVec_anti_vec]
    congr 2
    simp [Fin.sum_univ_four, testBQx, testBGx, testBreitA, testMetric, testMetricZ]
  hPQ := by
    rw [testVec_anti_vec]
    congr 2
    simp [Fin.sum_univ_four, testBPx, testBQx, testMetric, testMetricZ]
    ring
  hOnP := testB_onP t ht.le
  hOnQ := testB_onQ t ht.le
  hTransfer := by rw [testBc_sq t ht.le, testBw_sq t ht.le]; ring

theorem testB_static (t : ℝ) :
    testVec (testBPx t) - testVec (testBQx t) = schwingerSpatialSlash testBreitGam (testBQv t) := by
  rw [testBreit_slash, testVec, testVec, testVec, ← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_four, ← sub_smul]
  simp [testBPx, testBQx, testBQv]
  module

/-- Known answer: the `(0, 2)` entry of the on-shell spin matrix element is `-w²/2`. -/
theorem testB_spin_entry (t : ℝ) :
    testBOnShell t (schwingerSpinField testBreitGam (testBQv t ⨯₃ testBreitA)) 0 2 =
      -(testBw t ^ 2) / 2 := by
  rw [testBOnShell_apply]
  simp [testBPx, testBQx, testVec, testBreitA, testBQv, testGamma, testGammaZ,
    schwingerSpinField, schwingerSpinGenerator, testBreitGam, cross_apply, Fin.sum_univ_three,
    Fin.sum_univ_four, Matrix.mul_apply, Matrix.one_apply]
  ring

theorem testB_spin_nonzero (t : ℝ) (ht : 0 < t) :
    testBOnShell t (schwingerSpinField testBreitGam (testBQv t ⨯₃ testBreitA)) ≠ 0 := by
  intro h
  have h02 := testB_spin_entry t
  rw [h, Matrix.zero_apply, testBw_sq t ht.le] at h02
  linarith

/-- The static current at the Breit point, derived from the Gordon identity and the
commutator identity: it is `(2(F₁ + F₂)/2) (q × a)·J` for every `F₁`, `F₂`. -/
theorem testB_magnetic (t : ℝ) (ht : 0 < t) (F₁ F₂ : ℝ) :
    testBOnShell t (F₁ • schwingerSpatialSlash testBreitGam testBreitA + (F₂ / 1) •
        schwingerPauliStructure (testVec (testBPx t)) (testVec (testBQx t))
          (schwingerSpatialSlash testBreitGam testBreitA)) =
      ((2 * (F₁ + F₂)) / (2 * 1)) •
        testBOnShell t (schwingerSpinField testBreitGam (testBQv t ⨯₃ testBreitA)) := by
  have hK := testKinB t ht
  have hPauli : schwingerPauliStructure (testVec (testBPx t)) (testVec (testBQx t))
      (schwingerSpatialSlash testBreitGam testBreitA) =
      schwingerSpinField testBreitGam (testBQv t ⨯₃ testBreitA) := by
    have hC := schwinger_spatial_commutator_cross testBreitGam testBreitA (testBQv t)
      testBreitGam_anti
    have hAnt : testBQv t ⨯₃ testBreitA = -(testBreitA ⨯₃ testBQv t) := (neg_cross _ _).symm
    rw [schwingerPauliStructure, testB_static, hC, hAnt, schwingerSpinField,
      schwingerSpinField]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_smul]
    norm_num
  have hGordon := schwinger_gordon_identity (testBOnShell t) (testVec (testBPx t))
    (testVec (testBQx t)) (schwingerSpatialSlash testBreitGam testBreitA) 1 0 0 hK.hOnP hK.hOnQ
    hK.hGP hK.hGQ
  rw [hPauli, one_smul, add_zero, zero_div, zero_smul, zero_add] at hGordon
  rw [map_add, map_smul, map_smul, hGordon, hPauli, div_one, ← add_smul]
  congr 1
  ring

/-- Joint non-vacuity: the vertex family of the QF-03 end-to-end witness and the Breit
family satisfy every hypothesis of `schwinger_magnetic_moment` at once, with on-shell
charge renormalization. The theorem gives the Schwinger limit of the static magnetic
g-factor. -/
theorem testMagneticEndToEnd (alpha : ℝ) :
    (∀ lam, 0 < lam → Tendsto (fun t => 2 * (testF1ren alpha t lam + testF2 alpha t lam))
      (𝓝[>] 0) (𝓝 (2 * (1 + schwingerPauliRegIntegral alpha 1 0 lam)))) ∧
      Tendsto (fun lam => (limUnder (𝓝[>] 0)
          (fun t => 2 * (testF1ren alpha t lam + testF2 alpha t lam)) - 2) / 2)
        (𝓝[>] 0) (𝓝 (alpha / (2 * Real.pi))) := by
  have hForm : ∀ t, 0 < t → ∀ lam, 0 < lam → testVertex alpha t lam =
      testF1loop alpha t lam • testOnShell t (testVec testGx) +
        (testF2 alpha t lam / 1) • testOnShell t (schwingerPauliStructure (testVec (testPx t))
          (testVec testQx) (testVec testGx)) := by
    intro t ht lam _
    rw [testVertex, testOne_eq t ht, testF2, testF1loop, div_one]
    module
  have hVertex : ∀ t, 0 < t → ∀ lam, 0 < lam →
      ∃ (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → TestM),
        SchwingerSuppliedVertex testMetric testGamma (testOnShell t) (testVec (testPx t))
          (testVec testQx) (testVec testGx) 1 t lam alpha E s J (testVertex alpha t lam) :=
    fun t ht lam hlam => ⟨_, _, _, testSupplied alpha t lam ht hlam⟩
  have h := schwinger_magnetic_moment testMetric testGamma 1 alpha one_pos testOnShell
    (fun t => testVec (testPx t)) (fun _ => testVec testQx) (fun _ => testVec testGx)
    (fun t i => testMetric i * testPx t i) (fun _ i => testMetric i * testQx i)
    (fun _ i => testMetric i * testGx i) (fun t => -testC2 t) (fun _ => 0) testC0
    testBOnShell (fun t => testVec (testBPx t)) (fun t => testVec (testBQx t))
    (fun t i => testMetric i * testBPx t i) (fun t i => testMetric i * testBQx t i)
    (fun _ i => testMetric i * testBGx i) (fun _ => 0) (fun _ => 0)
    (fun t => testBc t ^ 2 + testBw t ^ 2) (fun _ => testBreitGam) (fun _ => testBreitA) testBQv
    (testVertex alpha) (testF1loop alpha) (testF2 alpha) (testF1ren alpha)
    (fun t lam => 2 * (testF1ren alpha t lam + testF2 alpha t lam))
    (fun lam => -testF1Forward alpha lam) (testF1Forward alpha)
    testKin hVertex testIndep_G_pauli hForm testKinB (fun _ _ => testBreitGam_anti)
    (fun t _ => testB_static t) (fun _ _ => by norm_num) testB_spin_nonzero
    (fun t ht lam _ => testB_magnetic t ht _ _)
    (fun _ _ _ _ => rfl) (testF1loop_forward alpha) (fun _ _ => rfl)
  exact h.2
end Coelestis.QuantumFieldTheory
