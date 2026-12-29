import Coelestis.Elasticity.EshelbyEllipsoidKelvinInteriorStrain
import Coelestis.Elasticity.EshelbyCenteredBallDerivativeExchange
import Coelestis.Elasticity.EshelbyBallVolumePotentials
import Coelestis.Elasticity.EshelbyKelvinScalarKernelIntegrability

/-!
# EA-14 · Uniform strain of the actual Kelvin volume displacement

For a constant eigenstrain in an ellipsoid in infinite equal-modulus
isotropic elasticity, the actual Kelvin dipole volume integral agrees on
the open interior with the differentiated Newtonian and radius volume
potentials. A local ball supplies the smooth even potential needed for
odd-derivative cancellation, while its complement is separated from the
pole. The actual symmetric interior displacement gradient is constant.
See Thomson, DOI 10.1017/CBO9780511996009.038, and Eshelby (1957),
DOI 10.1098/rspa.1957.0133. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric MvPolynomial Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

private abbrev Cartesian := Fin 3 → ℝ
private noncomputable abbrev V := eshelbyScalarVolumeIntegral

private theorem eshelby_kelvin_radial_kernel_values (z : Position) :
    eshelbyKelvinNewtonKernel (ofLp z) = (4 * Real.pi)⁻¹ * ‖z‖⁻¹ ∧
      eshelbyKelvinRadiusKernel (ofLp z) = -(8 * Real.pi)⁻¹ * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [eshelbyKelvinNewtonKernel, kelvinInvRadius, eshelbyKelvinRadiusKernel, Real.norm_eq_abs, sq_abs,
    and_self]

private theorem eshelby_newtonian_scalar_volume_eq (a : Cartesian) :
    eshelbyScalarVolumeIntegral (eshelbyEllipsoidRegion a) eshelbyKelvinNewtonKernel =
      fun x => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 x) := by
  funext x
  unfold eshelbyScalarVolumeIntegral eshelbyEllipsoidDensityPotential
  simp only [one_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change eshelbyKelvinNewtonKernel (x - ofLp y) = (4 * Real.pi)⁻¹ * ‖(toLp 2 x : Position) - y‖⁻¹
  have h := (eshelby_kelvin_radial_kernel_values ((toLp 2 x : Position) - y)).1
  simpa only [ofLp_sub, ofLp_toLp] using h

private theorem eshelby_radius_scalar_volume_eq (a : Cartesian) :
    eshelbyScalarVolumeIntegral (eshelbyEllipsoidRegion a) eshelbyKelvinRadiusKernel =
      fun x => eshelbyEllipsoidBiPotential a (toLp 2 x) := by
  funext x
  unfold eshelbyScalarVolumeIntegral eshelbyEllipsoidBiPotential
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change eshelbyKelvinRadiusKernel (x - ofLp y) = -(8 * Real.pi)⁻¹ * ‖(toLp 2 x : Position) - y‖
  have h := (eshelby_kelvin_radial_kernel_values ((toLp 2 x : Position) - y)).2
  simpa only [ofLp_sub, ofLp_toLp] using h

private theorem eshelby_polynomial_eval_contDiff (p : MvPolynomial (Fin 3) ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x : Cartesian => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)

private theorem eshelby_ball_volume_continuations (x : Cartesian) (r : ℝ) (hr : 0 < r) :
    ∃ p q : Cartesian → ℝ, ContDiff ℝ 1 p ∧ ContDiff ℝ 3 q ∧
      EqOn (V (ball (toLp 2 x : Position) r) eshelbyKelvinNewtonKernel) p
        {z | (toLp 2 z : Position) ∈ ball (toLp 2 x : Position) r} ∧
      EqOn (V (ball (toLp 2 x : Position) r) eshelbyKelvinRadiusKernel) q
        {z | (toLp 2 z : Position) ∈ ball (toLp 2 x : Position) r} := by
  obtain ⟨P, Q, _, _, hBall⟩ := eshelby_centered_ball_volume_polynomials r hr
  refine ⟨fun z => eval (z - x) P, fun z => eval (z - x) Q,
    (eshelby_polynomial_eval_contDiff P 1).comp (contDiff_id.sub contDiff_const),
    (eshelby_polynomial_eval_contDiff Q 3).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  all_goals
    intro z hz
    change (toLp 2 z : Position) ∈ ball (toLp 2 x) r at hz
    have hZ : (toLp 2 (z - x) : Position) = toLp 2 z - toLp 2 x := by
      apply (WithLp.ofLp_injective 2)
      simp only [ofLp_sub, ofLp_toLp]
    have hz' : (toLp 2 (z - x) : Position) ∈ ball 0 r := by
      rw [hZ, mem_ball, dist_zero_right]
      exact mem_ball.mp hz
    have hArg : x + (z - x) = z := by abel
    have hP := hBall (toLp 2 (z - x)) hz'
  · have hShift := eshelby_volume_ball_translation x (z - x) r eshelbyKelvinNewtonKernel
    rw [hArg] at hShift
    refine hShift.trans ?_
    unfold eshelbyScalarVolumeIntegral
    have hF (y : Position) : eshelbyKelvinNewtonKernel (z - x - ofLp y) =
        (4 * Real.pi)⁻¹ * ‖(toLp 2 (z - x) : Position) - y‖⁻¹ := by
      simpa only [ofLp_sub, ofLp_toLp] using
        (eshelby_kelvin_radial_kernel_values ((toLp 2 (z - x) : Position) - y)).1
    simp_rw [hF, integral_const_mul]
    exact hP.1
  · have hShift := eshelby_volume_ball_translation x (z - x) r eshelbyKelvinRadiusKernel
    rw [hArg] at hShift
    refine hShift.trans ?_
    unfold eshelbyScalarVolumeIntegral
    have hF (y : Position) : eshelbyKelvinRadiusKernel (z - x - ofLp y) =
        -(8 * Real.pi)⁻¹ * ‖(toLp 2 (z - x) : Position) - y‖ := by
      simpa only [ofLp_sub, ofLp_toLp] using
        (eshelby_kelvin_radial_kernel_values ((toLp 2 (z - x) : Position) - y)).2
    simp_rw [hF, integral_const_mul]
    exact hP.2

private theorem eshelby_kelvin_radius_second_eqOn (i j : Fin 3) :
    EqOn (kelvinPartial (kelvinPartial eshelbyKelvinRadiusKernel i) j)
      (eshelbyKelvinRadiusSecond i j) ({0}ᶜ : Set Cartesian) := by
  obtain ⟨_, _, _, _, _, _, hD⟩ := eshelby_kelvin_radius_third_data i j j
  have hFirst : EqOn (kelvinPartial eshelbyKelvinRadiusKernel i) (eshelbyKelvinRadiusFirst i)
      ({0}ᶜ : Set Cartesian) := fun z hz => (hD z hz).1.deriv
  intro z hz
  exact (eshelby_partial_eqOn (isClosed_singleton.isOpen_compl) hFirst j hz).trans
    (hD z hz).2.1.deriv

private theorem eshelby_kelvin_volume_kernel_derivative_value (lam μ : ℝ) (i j k : Fin 3)
    (z : Cartesian) (hz : z ≠ 0) :
    kelvinPartial (eshelbyKelvinScalarKernels lam μ i j) k z =
      μ⁻¹ * ((Pi.single j (1 : ℝ) : Cartesian) i) * eshelbyKelvinNewtonFirst k z +
        ((lam + μ) / (μ * (lam + 2 * μ))) * eshelbyKelvinRadiusThird i j k z := by
  obtain ⟨_, _, _, _, hN⟩ := eshelby_kelvin_newton_first_data k
  obtain ⟨_, _, _, _, _, _, hR⟩ := eshelby_kelvin_radius_third_data i j k
  have hY : Continuous (kelvinTranslate z k) := by
    apply continuous_pi
    intro l
    change Continuous (fun t : ℝ => z l + t * if l = k then 1 else 0)
    fun_prop
  have hY0 : kelvinTranslate z k 0 = z := by funext l; simp [kelvinTranslate]
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, kelvinTranslate z k t ∈ ({0}ᶜ : Set Cartesian) :=
    hY.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds (hY0.symm ▸ hz))
  have hR' := ((hR z hz).2.2).congr_of_eventuallyEq
    (hNear.mono fun _ ht => eshelby_kelvin_radius_second_eqOn i j ht)
  exact (((hN z hz).const_mul _).add (hR'.const_mul _)).deriv

set_option maxHeartbeats 900000 in
/-- At interior field points the actual Kelvin volume displacement equals its scalar-potential form. -/
theorem eshelby_ellipsoid_kelvin_volume_eq_potentials_interior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (hx : eshelbyConfocalLevel a x 0 < 1) (i : Fin 3) :
    eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) i =
      eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i := by
  let Ω := eshelbyEllipsoidRegion a
  let X : Position := toLp 2 x
  let Φ := fun y : Cartesian => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ := fun y : Cartesian => eshelbyEllipsoidBiPotential a (toLp 2 y)
  let C (j : Fin 3) := μ⁻¹ * ((Pi.single j 1 : Cartesian) i)
  let D := (lam + μ) / (μ * (lam + 2 * μ))
  let M := eshelbyIsotropicEigenstress lam μ E
  have hΩ : IsCompact Ω := isCompact_eshelby_ellipsoid_region a ha
  have hOpen : IsOpen {z : Position | eshelbyConfocalLevel a (ofLp z) 0 < 1} := by
    let e : Position ≃L[ℝ] Cartesian := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    change IsOpen {z : Position | eshelbyConfocalLevel a (e z) 0 < 1}
    apply isOpen_lt _ continuous_const
    unfold eshelbyConfocalLevel
    simp only [Fin.sum_univ_three]
    fun_prop
  have hNear : {z : Position | eshelbyConfocalLevel a (ofLp z) 0 < 1} ∈ 𝓝 X :=
    hOpen.mem_nhds hx
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hNear
  have hB : ball X r ⊆ Ω := fun y hy => (show eshelbyConfocalLevel a (ofLp y) 0 < 1 from hR hy).le
  obtain ⟨p, q, hp, hq, hpEq, hqEq⟩ := eshelby_ball_volume_continuations x r hr
  have hIntN (z : Cartesian) : IntegrableOn (fun y : Position => eshelbyKelvinNewtonKernel (z - ofLp y)) Ω := by
    have hLoc := (locallyIntegrable_inv_norm_sub (toLp 2 z : Position)).integrableOn_isCompact hΩ
    have hEq (y : Position) :
        eshelbyKelvinNewtonKernel (z - ofLp y) = (4 * Real.pi)⁻¹ * ‖y - (toLp 2 z : Position)‖⁻¹ := by
      rw [norm_sub_rev y (toLp 2 z : Position)]
      simpa only [ofLp_sub, ofLp_toLp] using
        (eshelby_kelvin_radial_kernel_values ((toLp 2 z : Position) - y)).1
    simp_rw [hEq]
    exact hLoc.const_mul _
  have hIntR (z : Cartesian) : IntegrableOn (fun y : Position => eshelbyKelvinRadiusKernel (z - ofLp y)) Ω := by
    have hEq (y : Position) :
        eshelbyKelvinRadiusKernel (z - ofLp y) = -(8 * Real.pi)⁻¹ * ‖(toLp 2 z : Position) - y‖ := by
      simpa only [ofLp_sub, ofLp_toLp] using
        (eshelby_kelvin_radial_kernel_values ((toLp 2 z : Position) - y)).2
    simp_rw [hEq]
    exact (((continuous_const.sub continuous_id).norm.const_mul _).continuousOn.integrableOn_compact hΩ)
  have hIN (k : Fin 3) : IntegrableOn (fun y => eshelbyKelvinNewtonFirst k (ofLp (X - y))) Ω :=
    (eshelby_kelvin_odd_scalar_jets_locallyIntegrable X k k k).1.integrableOn_isCompact hΩ
  have hIR (j k : Fin 3) : IntegrableOn (fun y => eshelbyKelvinRadiusThird i j k (ofLp (X - y))) Ω :=
    (eshelby_kelvin_odd_scalar_jets_locallyIntegrable X i j k).2.integrableOn_isCompact hΩ
  have hΦ (k : Fin 3) : HasDerivAt (fun t => Φ (kelvinTranslate x k t))
      (V Ω (eshelbyKelvinNewtonFirst k) x) 0 := by
    obtain ⟨hF₀, hF₁, hEven, hOdd, hD₁⟩ := eshelby_kelvin_newton_first_data k
    have h := eshelby_centered_ball_first_volume_derivative Ω hΩ x r hr hB eshelbyKelvinNewtonKernel
      (eshelbyKelvinNewtonFirst k) k hEven hOdd hF₀ hF₁ hD₁ hIntN
      (by simpa only [ofLp_sub, ofLp_toLp] using hIN k) p hp hpEq
    rw [eshelby_newtonian_scalar_volume_eq a] at h
    exact h
  have hΨ (j k : Fin 3) : HasDerivAt (fun t =>
      kelvinPartial (kelvinPartial Ψ i) j (kelvinTranslate x k t))
      (V Ω (eshelbyKelvinRadiusThird i j k) x) 0 := by
    obtain ⟨hF₀, hF₁, hF₂, hF₃, hEven, hOdd, hJets⟩ := eshelby_kelvin_radius_third_data i j k
    have h := eshelby_centered_ball_third_volume_derivative Ω hΩ x r hr hB eshelbyKelvinRadiusKernel
      (eshelbyKelvinRadiusFirst i) (eshelbyKelvinRadiusSecond i j) (eshelbyKelvinRadiusThird i j k)
      i j k hEven hOdd hF₀ hF₁ hF₂ hF₃
      (fun z hz => (hJets z hz).1) (fun z hz => (hJets z hz).2.1) (fun z hz => (hJets z hz).2.2)
      hIntR (by simpa only [ofLp_sub, ofLp_toLp] using hIR j k) q hq hqEq
    rw [eshelby_radius_scalar_volume_eq a] at h
    exact h
  let g (j k : Fin 3) (y : Position) :=
    M j k * (C j * eshelbyKelvinNewtonFirst k (ofLp (X - y)) +
      D * eshelbyKelvinRadiusThird i j k (ofLp (X - y)))
  have hg (j k : Fin 3) : IntegrableOn (g j k) Ω :=
    (((hIN k).const_mul (C j)).add ((hIR j k).const_mul D)).const_mul (M j k)
  have hPair (j k : Fin 3) : (∫ y in Ω, g j k y) =
      M j k * kelvinPartial (fun z => C j * Φ z + D * kelvinPartial (kelvinPartial Ψ i) j z) k x := by
    unfold g
    rw [integral_const_mul, integral_add ((hIN k).const_mul _) ((hIR j k).const_mul _),
      integral_const_mul, integral_const_mul]
    have hSum : HasDerivAt
        (fun t : ℝ => C j * Φ (kelvinTranslate x k t) +
          D * kelvinPartial (kelvinPartial Ψ i) j (kelvinTranslate x k t))
        (C j * V Ω (eshelbyKelvinNewtonFirst k) x + D * V Ω (eshelbyKelvinRadiusThird i j k) x) 0 :=
      ((hΦ k).const_mul _).add ((hΨ j k).const_mul _)
    exact congrArg (M j k * ·) (by simpa only [V, eshelbyScalarVolumeIntegral, X, ofLp_sub, ofLp_toLp,
      kelvinPartial] using hSum.deriv.symm)
  rw [eshelby_ellipsoid_kelvin_volume_kernel_eq a lam μ ν hμ hν hLam hLong E X i]
  unfold eshelbyEllipsoidKelvinPotentialDisplacement
  change -(∫ y in Ω, ∑ j : Fin 3, ∑ k : Fin 3, M j k *
    kelvinPartial (eshelbyKelvinScalarKernels lam μ i j) k (ofLp (X - y))) =
    0 - ∑ j : Fin 3, ∑ k : Fin 3, M j k *
      kelvinPartial (fun z => C j * Φ z + D * kelvinPartial (kelvinPartial Ψ i) j z) k x
  rw [zero_sub]
  congr 1
  calc
    _ = ∫ y in Ω, ∑ j : Fin 3, ∑ k : Fin 3, g j k y := by
      apply integral_congr_ae
      filter_upwards [(volume.restrict Ω).ae_ne X] with y hy
      have hz : ofLp (X - y) ≠ 0 := by
        intro h
        have h0 : X - y = 0 := by
          simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) h
        exact hy.symm (sub_eq_zero.mp h0)
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (M j k * ·) (eshelby_kelvin_volume_kernel_derivative_value lam μ i j k _ hz)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hg j k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun k _ => hg j k)]
      exact Finset.sum_congr rfl fun k _ => hPair j k

/-- The symmetric coordinate gradient of the actual Kelvin volume displacement is uniform inside the ellipsoid. -/
theorem eshelby_ellipsoid_kelvin_actual_uniform_strain (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ S : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) ∧
      ∀ (x : Fin 3 → ℝ), eshelbyConfocalLevel a x 0 < 1 → ∀ i j,
        (kelvinPartial (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j x +
          kelvinPartial (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) j) i x) / 2 =
          S i j := by
  let U : Set Cartesian := {y | eshelbyConfocalLevel a y 0 < 1}
  have hU : IsOpen U := by
    unfold U
    apply isOpen_lt _ continuous_const
    unfold eshelbyConfocalLevel
    simp only [Fin.sum_univ_three]
    fun_prop
  have hEq (i : Fin 3) : EqOn (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i)
      (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y i) U :=
    fun y hy => eshelby_ellipsoid_kelvin_volume_eq_potentials_interior a ha lam μ ν hμ hν hLam hLong E y hy i
  obtain ⟨S, hS, hInterior⟩ := eshelby_ellipsoid_kelvin_potential_uniform_strain a ha lam μ E
  refine ⟨S, hS, ?_⟩
  intro x hx i j
  rw [eshelby_partial_eqOn hU (hEq i) j hx, eshelby_partial_eqOn hU (hEq j) i hx]
  exact hInterior x hx i j

end Coelestis.Elasticity
