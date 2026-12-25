import Coelestis.QuantumFieldTheory.SchwingerChargeRenormalization
import CoelestisTest.QuantumFieldTheory.SchwingerGFactorAssembly

/-!
Tests for `SchwingerChargeRenormalization`.

* Known answer for the on-shell counterterm: with `F₁loop t = 3 + t`, the
  charge condition forces `δ = -3`. A wrong counterterm violates it.
* Non-vacuity of `schwinger_static_g_factor`: the explicit family of the
  QF-03 end-to-end witness (`CoelestisTest.QuantumFieldTheory.SchwingerGFactorAssembly`)
  satisfies every hypothesis. Its loop Dirac form factor is
  `testF1loop = testVertexCoeffG - testF2`. The forward limit of `testF1loop` is
  proved here from the continuity of the explicit parameter integrals in `t`
  at fixed `λ > 0`. The counterterm is the on-shell subtraction, and the static
  g-factor of the family satisfies `(g(λ) - 2)/2 → alpha/(2π)`.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

/-- Known answer: for `F₁loop t = 3 + t`, the on-shell counterterm is `-3`. -/
example : Tendsto (fun t : ℝ => 1 + (3 + t) + (-3)) (𝓝[>] 0) (𝓝 1) := by
  refine (schwinger_on_shell_counterterm (fun t => 3 + t) _ 3 (-3) (fun _ _ => rfl) ?_).2 rfl
  have h : Tendsto (fun t : ℝ => 3 + t) (𝓝 0) (𝓝 (3 + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  rw [add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A counterterm other than the on-shell one violates the charge condition. -/
example : ¬ Tendsto (fun t : ℝ => 1 + (3 + t) + (-2)) (𝓝[>] 0) (𝓝 1) := by
  intro hOne
  have h : Tendsto (fun t : ℝ => 3 + t) (𝓝 0) (𝓝 (3 + 0)) :=
    (continuous_const.add continuous_id).tendsto 0
  rw [add_zero] at h
  have := (schwinger_on_shell_counterterm (fun t => 3 + t) _ 3 (-2) (fun _ _ => rfl)
    (h.mono_left nhdsWithin_le_nhds)).1 hOne
  norm_num at this

/-- The `ū γ^μ u` integrand of the family is jointly continuous in the
transfer and the Feynman parameters at fixed `λ > 0`. -/
theorem testIntG_joint_cont (lam : ℝ) (hlam : 0 < lam) :
    Continuous fun q : (ℝ × ℝ) × ℝ => testIntG q.1.1 lam q.1.2 q.2 := by
  have hΔ : Continuous fun q : (ℝ × ℝ) × ℝ =>
      schwingerVertexDenominator 1 q.1.1 lam q.2 (1 - q.1.2 - q.2) := by
    unfold schwingerVertexDenominator
    fun_prop
  have hD : Continuous fun q : (ℝ × ℝ) × ℝ =>
      32 * Real.pi ^ 2 *
        max (schwingerVertexDenominator 1 q.1.1 lam q.2 (1 - q.1.2 - q.2)) (testFloor lam) :=
    continuous_const.mul (hΔ.max continuous_const)
  have hN : Continuous fun q : (ℝ × ℝ) × ℝ => testNorm q.1.1 lam q.2 (1 - q.1.2 - q.2) := by
    refine continuous_const.div hD fun q => ?_
    have h1 := testFloor_pos lam hlam
    have h2 := le_max_right
      (schwingerVertexDenominator 1 q.1.1 lam q.2 (1 - q.1.2 - q.2)) (testFloor lam)
    have hπ : 0 < 32 * Real.pi ^ 2 := by positivity
    exact (mul_pos hπ (lt_of_lt_of_le h1 h2)).ne'
  have hM : Continuous fun q : (ℝ × ℝ) × ℝ =>
      testNumG 1 (testC0 q.1.1) q.2 (1 - q.1.2 - q.2) := by
    unfold testNumG testC0
    fun_prop
  exact hN.mul hM

/-- The `ū γ^μ u` coefficient of the family is continuous in the transfer. -/
theorem testVertexCoeffG_cont (alpha lam : ℝ) (hlam : 0 < lam) :
    Continuous fun t => testVertexCoeffG alpha t lam := by
  have hInner : Continuous fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(1 - p.2), testIntG p.1 lam p.2 x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ => fun x => testIntG p.1 lam p.2 x) (testIntG_joint_cont lam hlam)
      (by fun_prop)
  have hOuter : Continuous fun t => ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), testIntG t lam z x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t z => ∫ x in (0 : ℝ)..(1 - z), testIntG t lam z x) hInner 0 1
  exact hOuter.const_mul _

/-- The Pauli form factor of the family is the regulated integral. -/
theorem testF2_eq (alpha t lam : ℝ) (ht : 0 < t) (hlam : 0 < lam) :
    testF2 alpha t lam = schwingerPauliRegIntegral alpha 1 t lam := by
  have hForm : testVertex alpha t lam =
      testF1loop alpha t lam • testOnShell t (testVec testGx) +
        (testF2 alpha t lam / 1) • testOnShell t (schwingerPauliStructure (testVec (testPx t))
          (testVec testQx) (testVec testGx)) := by
    rw [testVertex, testOne_eq t ht, testF2, testF1loop, div_one]
    module
  exact schwinger_supplied_vertex_pauli_form_factor testMetric testGamma (testOnShell t)
    (testVec (testPx t)) (testVec testQx) (testVec testGx)
    (fun i => testMetric i * testPx t i) (fun i => testMetric i * testQx i)
    (fun i => testMetric i * testGx i) (-testC2 t) 0 (testC0 t) 1 t lam alpha
    (testLoopE t lam) (fun _ _ => 0) (testLoopJ t lam) (testVertex alpha t lam)
    (testF1loop alpha t lam) (testF2 alpha t lam) one_pos ht.le hlam (testKin t ht)
    (testSupplied alpha t lam ht hlam) (testIndep_G_pauli t ht) hForm

/-- Forward limit of the loop Dirac form factor of the family. -/
noncomputable def testF1Forward (alpha lam : ℝ) : ℝ :=
  testVertexCoeffG alpha 0 lam - schwingerPauliRegIntegral alpha 1 0 lam

theorem testF1loop_forward (alpha lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun t => testF1loop alpha t lam) (𝓝[>] 0) (𝓝 (testF1Forward alpha lam)) := by
  have hG : Tendsto (fun t => testVertexCoeffG alpha t lam) (𝓝[>] 0)
      (𝓝 (testVertexCoeffG alpha 0 lam)) :=
    ((testVertexCoeffG_cont alpha lam hlam).tendsto 0).mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun t => schwingerPauliRegIntegral alpha 1 t lam) (𝓝[>] 0)
      (𝓝 (schwingerPauliRegIntegral alpha 1 0 lam)) :=
    (schwinger_pauli_reg_transfer_continuity alpha 1 lam one_pos hlam).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine (hG.sub hP).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [testF1loop, ← testF2, testF2_eq alpha t lam ht hlam]

/-- Renormalized Dirac form factor of the family (on-shell subtraction). -/
noncomputable def testF1ren (alpha t lam : ℝ) : ℝ :=
  1 + testF1loop alpha t lam + -testF1Forward alpha lam

/-- Non-vacuity: the family satisfies every hypothesis of
`schwinger_static_g_factor`, so its static g-factor has the Schwinger limit. -/
theorem testStaticEndToEnd (alpha : ℝ) :
    (∀ lam, 0 < lam → Tendsto (fun t => testF1ren alpha t lam) (𝓝[>] 0) (𝓝 1)) ∧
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
  have hSpin : ∀ t, 0 < t → ∀ lam, 0 < lam →
      testOnShell t (testF1ren alpha t lam • testVec testGx + (testF2 alpha t lam / 1) •
        schwingerPauliStructure (testVec (testPx t)) (testVec testQx) (testVec testGx)) =
      (testF1ren alpha t lam * (-testC2 t / 2)) • testOnShell t 1 +
        ((testF1ren alpha t lam + testF2 alpha t lam) / 1) •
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
  have h := schwinger_static_g_factor testMetric testGamma 1 alpha one_pos testOnShell
    (fun t => testVec (testPx t)) (fun _ => testVec testQx) (fun _ => testVec testGx)
    (fun t i => testMetric i * testPx t i) (fun _ i => testMetric i * testQx i)
    (fun _ i => testMetric i * testGx i) (fun t => -testC2 t) (fun _ => 0) testC0
    (testVertex alpha) (testF1loop alpha) (testF2 alpha) (testF1ren alpha)
    (fun t lam => testF1ren alpha t lam * (-testC2 t / 2))
    (fun t lam => testF1ren alpha t lam + testF2 alpha t lam)
    (fun lam => -testF1Forward alpha lam) (testF1Forward alpha)
    testKin hVertex testIndep_G_pauli hForm testIndep_one_pauli hSpin
    (fun _ _ _ _ => rfl) (testF1loop_forward alpha) (fun _ _ => rfl)
  exact ⟨h.1, h.2.2.2⟩

end Coelestis.QuantumFieldTheory
