import Coelestis.ContinuumMechanics.CauchyTetrahedronDegenerateNormals
import Coelestis.ContinuumMechanics.CauchyShrinkingCubeTorque
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# FL-04 · Cauchy traction from a physical tetrahedral integral balance

The faces of the coordinate-intercept tetrahedron are parametrized by affine charts on
the planar unit triangle. Each surface integral has the corresponding constant Euclidean
area Jacobian. The residual force is a volume integral of bounded body force minus inertia
on the homothetic tetrahedron. Lebesgue volume scaling bounds the residual by a cubic
term, while continuity of traction gives the face limits after division by the squared
scale. Continuity in the normal extends the resulting equation across coordinate planes
and gives action and reaction on coordinate faces. The shrinking-cube angular balance
then supplies the vanishing local traction couple and the symmetry of stress.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix Pointwise Topology

namespace Coelestis.ContinuumMechanics

/-- The closed reference triangle for the affine charts of all four faces. -/
def cauchyTriangle : Set (Fin 2 → ℝ) :=
  Icc 0 1 ∩ {u | u 0 + u 1 ≤ 1}

/-- Reference face charts at intercept-plane offset one. -/
noncomputable def cauchyTetraFaceChart (n : Fin 3 → ℝ) (face : Option (Fin 3))
    (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let v := cauchyTetraIntercept n 1
  match face with
  | none => v 0 + u 0 • (v 1 - v 0) + u 1 • (v 2 - v 0)
  | some i => u 0 • (![v 2, v 0, v 1] i) + u 1 • (![v 1, v 2, v 0] i)

/-- Outward face normals, for a unit inclined normal with nonzero components. -/
noncomputable def cauchyTetraOutwardNormal (n : Fin 3 → ℝ) :
    Option (Fin 3) → Fin 3 → ℝ
  | none => n
  | some i => if 0 ≤ n i then -cauchyAxis i else cauchyAxis i

/-- The translated tetrahedron with intercept-plane offset ε. -/
noncomputable def cauchyTetraRegion (x n : Fin 3 → ℝ) (ε : ℝ) : Set (Fin 3 → ℝ) :=
  (fun q => x + ε • q) '' convexHull ℝ (insert 0 (range (cauchyTetraIntercept n 1)))

/-- Traction integrated over a physical face using its affine chart. The area
Jacobian is the norm of the cross product of the two chart derivatives. -/
noncomputable def cauchyTetraSurfaceForce
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x n : Fin 3 → ℝ) (ε : ℝ) (face : Option (Fin 3)) : Fin 3 → ℝ :=
  (2 * cauchyTetraFaceArea n ε face) •
    (∫ u in cauchyTriangle, traction (cauchyTetraOutwardNormal n face)
      (x + ε • cauchyTetraFaceChart n face u))

/-- The integrated linear momentum balance on actual tetrahedra gives the local
force identity for a nondegenerate inclined normal. The density is the net force
per volume, including the inertial term. -/
theorem cauchy_local_force_of_tetrahedron_integrals
    (x n : Fin 3 → ℝ) (hunit : (∑ i, n i ^ 2) = 1) (hn : ∀ i, n i ≠ 0)
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hSpace : ∀ m, Continuous (traction m))
    (density : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (B : ℝ)
    (hDensity : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn density (cauchyTetraRegion x n ε) ∧
      ∀ y ∈ cauchyTetraRegion x n ε, ‖density y‖ ≤ B)
    (hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑ j, cauchyTetraSurfaceForce traction x n ε j) +
        (∫ y in cauchyTetraRegion x n ε, density y) = 0) :
    traction n x + ∑ i, |n i| • traction (cauchyTetraOutwardNormal n (some i)) x = 0 := by
  classical
  let K := convexHull ℝ (insert 0 (range (cauchyTetraIntercept n 1)))
  have hK : IsCompact K :=
    ((finite_range (cauchyTetraIntercept n 1)).insert 0).isCompact_convexHull ℝ
  have hV (ε : ℝ) (hε : 0 < ε) :
      volume.real (cauchyTetraRegion x n ε) = ε ^ 3 * volume.real K := by
    have hImage : cauchyTetraRegion x n ε = (fun y => y + x) '' (ε • K) := by
      simp only [cauchyTetraRegion, ← Set.image_smul, Set.image_image, add_comm x]
      rfl
    rw [measureReal_def, hImage, image_add_right, measure_preimage_add_right,
      Measure.addHaar_smul_of_nonneg volume hε.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ε ^ Module.finrank ℝ (Fin 3 → ℝ))]
    simp [measureReal_def]
  let body (ε : ℝ) := ∫ y in cauchyTetraRegion x n ε, density y
  have hBody : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖body ε‖ ≤ (B * volume.real K) * ε ^ 3 := by
    filter_upwards [self_mem_nhdsWithin, hDensity] with ε (hε : 0 < ε) hb
    have hs : IsCompact (cauchyTetraRegion x n ε) :=
      hK.image (show Continuous (fun q : Fin 3 → ℝ => x + ε • q) by fun_prop)
    let : IsFiniteMeasure (volume.restrict (cauchyTetraRegion x n ε)) :=
      isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
    have hNorm : ∀ᵐ y ∂(volume.restrict (cauchyTetraRegion x n ε)), ‖density y‖ ≤ B :=
      (ae_restrict_iff' hs.measurableSet).2 (ae_of_all _ hb.2)
    calc
      ‖body ε‖ ≤ B * volume.real (cauchyTetraRegion x n ε) := by
        simpa only [body, measureReal_restrict_apply_univ] using
          norm_integral_le_of_norm_le_const hNorm
      _ = (B * volume.real K) * ε ^ 3 := by rw [hV ε hε]; ring
  have hTriangle : IsCompact cauchyTriangle :=
    isCompact_Icc.inter_right (isClosed_le ((continuous_apply 0).add (continuous_apply 1))
      continuous_const)
  have hTriangleMass : 0 < volume.real cauchyTriangle := by
    have hSub : Icc (0 : Fin 2 → ℝ) (fun _ => 1 / 2) ⊆ cauchyTriangle := by
      intro u hu
      have h0 : u 0 ≤ (1 : ℝ) / 2 := hu.2 0
      have h1 : u 1 ≤ (1 : ℝ) / 2 := hu.2 1
      exact ⟨⟨hu.1, fun i => (hu.2 i).trans (by norm_num)⟩,
        show u 0 + u 1 ≤ 1 by linarith⟩
    apply (ENNReal.toReal_pos ?_ hTriangle.measure_lt_top.ne)
    have hSmall : (0 : ℝ≥0∞) < volume (Icc (0 : Fin 2 → ℝ) (fun _ => 1 / 2)) := by
      rw [Real.volume_Icc_pi, Fin.prod_univ_two]
      have hHalf : ENNReal.ofReal ((1 : ℝ) / 2 - 0) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        norm_num
      exact pos_iff_ne_zero.mpr (mul_ne_zero hHalf hHalf)
    exact (hSmall.trans_le (measure_mono hSub)).ne'
  let A (j : Option (Fin 3)) := 2 * cauchyTetraFaceArea n 1 j
  let S (ε : ℝ) : Fin 3 → ℝ :=
    ∑ j, A j • (∫ u in cauchyTriangle,
      traction (cauchyTetraOutwardNormal n j) (x + ε • cauchyTetraFaceChart n j u))
  have hSum : Tendsto S (𝓝[>] 0)
      (𝓝 (∑ j, A j • (volume.real cauchyTriangle • traction (cauchyTetraOutwardNormal n j) x))) := by
    apply tendsto_finsetSum
    intro j _
    apply tendsto_const_nhds.smul
    let F (ε : ℝ) (u : Fin 2 → ℝ) :=
      traction (cauchyTetraOutwardNormal n j) (x + ε • cauchyTetraFaceChart n j u)
    have hChart : Continuous (cauchyTetraFaceChart n j) := by
      cases j <;> unfold cauchyTetraFaceChart <;> dsimp <;> fun_prop
    have hF : Continuous (Function.uncurry F) :=
      (hSpace _).comp (continuous_const.add (continuous_fst.smul (hChart.comp continuous_snd)))
    have hInt := continuous_parametric_integral_of_continuous (μ := volume) hF hTriangle
    have hZero : (∫ u in cauchyTriangle, F 0 u) =
        volume.real cauchyTriangle • traction (cauchyTetraOutwardNormal n j) x := by
      simp [F, integral_const]
    have hAt : Tendsto (fun ε : ℝ => ∫ u in cauchyTriangle, F ε u) (𝓝 0)
        (𝓝 (∫ u in cauchyTriangle, F 0 u)) := hInt.continuousAt
    rw [hZero] at hAt
    exact hAt.mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖S ε‖ ≤ (B * volume.real K) * ε := by
    filter_upwards [self_mem_nhdsWithin, hBalance, hBody] with ε (hε : 0 < ε) hb hbd
    have hSurface (j : Option (Fin 3)) :
        cauchyTetraSurfaceForce traction x n ε j = ε ^ 2 •
          (A j • (∫ u in cauchyTriangle, traction (cauchyTetraOutwardNormal n j)
            (x + ε • cauchyTetraFaceChart n j u))) := by
      have hScale := cauchy_tetrahedron_face_area_scale n 1 ε hn hunit zero_lt_one hε j
      rw [mul_one] at hScale
      unfold cauchyTetraSurfaceForce A
      rw [hScale, smul_smul]
      ring_nf
    simp_rw [hSurface, ← Finset.smul_sum] at hb
    have hEq : ε ^ 2 • S ε = -body ε := eq_neg_of_add_eq_zero_left hb
    apply (mul_le_mul_iff_right₀ (pow_pos hε 2)).mp
    calc
      ε ^ 2 * ‖S ε‖ = ‖ε ^ 2 • S ε‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ = ‖body ε‖ := by rw [hEq, norm_neg]
      _ ≤ ε ^ 2 * ((B * volume.real K) * ε) := hbd.trans_eq (by ring)
  have hLinear : Tendsto (fun ε : ℝ => (B * volume.real K) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun ε : ℝ => (B * volume.real K) * ε) (𝓝[>] 0) (𝓝 ((B * volume.real K) * 0)))
  have hZero := tendsto_nhds_unique hSum (squeeze_zero_norm' hSmall hLinear)
  have hAreas := cauchy_tetrahedron_face_area_ratios n 1 hn hunit zero_lt_one
  have hFactor : (∑ j, A j • (volume.real cauchyTriangle • traction (cauchyTetraOutwardNormal n j) x)) =
      (2 * cauchyTetraFaceArea n 1 none * volume.real cauchyTriangle) •
        (traction n x + ∑ i, |n i| • traction (cauchyTetraOutwardNormal n (some i)) x) := by
    rw [Fintype.sum_option, smul_add, Finset.smul_sum]
    congr 1
    · simp [A, cauchyTetraOutwardNormal, smul_smul]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [A, hAreas.2.2 i, smul_smul]
      congr 1
      ring
  rw [hFactor] at hZero
  exact (smul_eq_zero.mp hZero).resolve_left (by positivity [hAreas.2.1])

/-- The linear momentum balances determine a unique symmetric Cauchy stress at
the test point with continuous traction and an angular balance on shrinking
centred cubes. Coordinate action and reaction and the vanishing local traction
couple are derived. -/
theorem cauchy_stress_of_tetrahedron_integrals
    (x : Fin 3 → ℝ)
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hSpace : ∀ m, Continuous (traction m))
    (hNormal : ContinuousOn (fun m => traction m x) {m | (∑ i, m i ^ 2) = 1})
    (density : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (B : ℝ)
    (hDensity : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → (∀ i, n i ≠ 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn density (cauchyTetraRegion x n ε) ∧
      ∀ y ∈ cauchyTetraRegion x n ε, ‖density y‖ ≤ B)
    (hBalance : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → (∀ i, n i ≠ 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∑ j, cauchyTetraSurfaceForce traction x n ε j) +
          (∫ y in cauchyTetraRegion x n ε, density y) = 0)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    (qPos qNeg : Fin 3 → K → (Fin 3 → ℝ))
    (hqPos : ∀ i, Continuous (qPos i)) (hqNeg : ∀ i, Continuous (qNeg i))
    (hPos : ∀ i, (∫ y, qPos i y ∂μ) = cauchyAxis i)
    (hNeg : ∀ i, (∫ y, qNeg i y ∂μ) = -cauchyAxis i)
    (bodyMoment : ℝ → (Fin 3 → ℝ)) (M : ℝ)
    (hBodyMoment : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖bodyMoment ε‖ ≤ M * ε ^ 4)
    (hAngular : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (4 * ε ^ 3) • (∑ i, (
        (∫ y, qPos i y ⨯₃ traction (cauchyAxis i) (x + ε • qPos i y) ∂μ) +
        (∫ y, qNeg i y ⨯₃ traction (-cauchyAxis i) (x + ε • qNeg i y) ∂μ))) +
        bodyMoment ε = 0) :
    ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
      σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = traction n x := by
  classical
  let T (m : Fin 3 → ℝ) := traction m x
  let faceForce (m : Fin 3 → ℝ) := ∑ i,
    (max (m i) 0 • T (-cauchyAxis i) + max (-(m i)) 0 • T (cauchyAxis i))
  have hPiece (m : Fin 3 → ℝ) (i : Fin 3) :
      |m i| • T (cauchyTetraOutwardNormal m (some i)) =
        max (m i) 0 • T (-cauchyAxis i) + max (-(m i)) 0 • T (cauchyAxis i) := by
    by_cases h : 0 ≤ m i
    · simp [cauchyTetraOutwardNormal, h, abs_of_nonneg]
    · have hi := lt_of_not_ge h
      simp [cauchyTetraOutwardNormal, h, abs_of_neg hi, hi.le]
  have hFaceCont : Continuous faceForce := by
    unfold faceForce
    fun_prop
  have hForce (m : Fin 3 → ℝ) (hm : (∑ i, m i ^ 2) = 1) : T m + faceForce m = 0 := by
    let nondeg : Set (Fin 3 → ℝ) := {v | ∀ i, v i ≠ 0}
    have hDense : Dense nondeg := by
      have hSet : nondeg = univ.pi (fun _ => ({0} : Set ℝ)ᶜ) := by
        ext v
        simp [nondeg]
      rw [hSet]
      exact dense_pi univ (fun _ _ => dense_compl_singleton (0 : ℝ))
    have : NeBot (𝓝[nondeg] m) := mem_closure_iff_nhdsWithin_neBot.mp (hDense m)
    let radius (v : Fin 3 → ℝ) := Real.sqrt (∑ i, v i ^ 2)
    let normalize (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v i / radius v
    have hRadius : Continuous radius := by
      unfold radius
      exact (continuous_finsetSum _ fun _ _ => by fun_prop).sqrt
    have hr : radius m = 1 := by simp [radius, hm]
    have hnm : normalize m = m := by ext i; simp [normalize, hr]
    have hRadiusNe : radius m ≠ 0 := hr.trans_ne one_ne_zero
    have hCont : ContinuousAt normalize m :=
      continuousAt_pi.2 fun i =>
        (continuous_apply i).continuousAt.div hRadius.continuousAt hRadiusNe
    have hNorm : Tendsto normalize (𝓝[nondeg] m) (𝓝 m) := by
      simpa only [hnm] using hCont.tendsto.mono_left nhdsWithin_le_nhds
    have hUnitAndNondeg : ∀ᶠ v in 𝓝[nondeg] m,
        (∑ i, normalize v i ^ 2) = 1 ∧ ∀ i, normalize v i ≠ 0 := by
      have hRadiusEventually : ∀ᶠ v in 𝓝[nondeg] m, radius v ≠ 0 :=
        ((hRadius.continuousAt.ne_iff_eventually_ne continuousAt_const).1
          hRadiusNe).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hRadiusEventually] with v hv hz
      refine ⟨?_, fun i => div_ne_zero (hv i) hz⟩
      simp_rw [normalize, div_pow]
      have hSq : radius v ^ 2 = ∑ i, v i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))
      rw [← Finset.sum_div, ← hSq, div_self (pow_ne_zero _ hz)]
    have hTc : Tendsto T (𝓝[{v | (∑ i, v i ^ 2) = 1}] m) (𝓝 (T m)) :=
      hNormal m hm
    have hT : Tendsto (fun v => T (normalize v)) (𝓝[nondeg] m) (𝓝 (T m)) :=
      hTc.comp (tendsto_nhdsWithin_iff.mpr ⟨hNorm, hUnitAndNondeg.mono fun _ h => h.1⟩)
    have hLim := hT.add (hFaceCont.continuousAt.tendsto.comp hNorm)
    have hZero : (fun v => T (normalize v) + faceForce (normalize v)) =ᶠ[𝓝[nondeg] m] fun _ => 0 := by
      filter_upwards [hUnitAndNondeg] with v ⟨hu, hnz⟩
      have hf := cauchy_local_force_of_tetrahedron_integrals x (normalize v) hu hnz
        traction hSpace density B (hDensity _ hu hnz) (hBalance _ hu hnz)
      simpa only [T, faceForce, hPiece] using hf
    exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' hZero.symm)
  have hOpp (i : Fin 3) : T (-cauchyAxis i) = -T (cauchyAxis i) := by
    have hAxis : (∑ j, cauchyAxis i j ^ 2) = 1 := by
      simp [cauchyAxis, Pi.single_apply, Finset.sum_ite_eq']
    apply eq_neg_of_add_eq_zero_right
    have h := hForce (cauchyAxis i) hAxis
    rw [show faceForce (cauchyAxis i) = T (-cauchyAxis i) by
      unfold faceForce
      rw [Finset.sum_eq_single i]
      · simp [cauchyAxis]
      · intro j _ hj
        simp [cauchyAxis, hj]
      · simp] at h
    exact h
  have hTorque := cauchy_local_couple_from_shrinking_cube μ x qPos qNeg hqPos hqNeg
    hPos hNeg traction hSpace hOpp bodyMoment M hBodyMoment hAngular
  apply cauchy_stress_of_tetrahedral_balance T hOpp _ hTorque
  intro m hm
  simpa only [faceForce, ← hPiece, cauchyTetraOutwardNormal] using hForce m hm

end Coelestis.ContinuumMechanics
