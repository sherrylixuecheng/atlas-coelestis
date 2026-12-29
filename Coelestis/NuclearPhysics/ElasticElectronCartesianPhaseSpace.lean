import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Coelestis.NuclearPhysics.ElasticElectronPhaseSpace
import Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficient

/-!
# NP-21 · Cartesian final-state phase space in the laboratory

The incoming massless lepton travels along the third spatial coordinate and the target
of mass `M > 0` is at rest. The outgoing lepton momentum `q` has energy `‖q‖`, and the
outgoing target momentum `p` has energy `√(M² + ‖p‖²)`. Use the two standard on-shell final
leg factors `d³pᵢ / (2Eᵢ(2π)³)` and the overall `(2π)⁴` from conservation of four-momentum.
Spatial conservation uses the exact Dirac measure pulled back by the affine reflection
`p ↦ k − q − p`. In the lab the energy constraint is regularized by the normalized box
of width `2ε`.

Integrating the recoil Dirac measure and using the Euclidean polar disintegration of volume
produces `labPhaseSpaceBox` as the angular density at each `ε > 0`, tested against arbitrary
measurable nonnegative functions on directions. The radial shell limit can then be taken
by NP-21.11. The energy constraint also bounds the radial support uniformly in direction.
Dominated convergence then gives the integrated shell limit against every nonnegative
measurable angular weight with finite surface integral. The on-shell leg factors are inputs,
and the energy regulator is defined in the lab frame.

Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Coelestis.NuclearPhysics

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Scattering variable for a unit direction `ω` and a beam along coordinate 2. -/
noncomputable def labHalfAngleSq (ω : V3) : ℝ := (1 - ω 2) / 2

/-- Positive on-shell energy of a recoil particle with spatial momentum `p`. -/
noncomputable def labCartesianTargetEnergy (M : ℝ) (p : V3) : ℝ :=
  Real.sqrt (M ^ 2 + ‖p‖ ^ 2)

/-- Normalized laboratory box on energy defect. -/
noncomputable def labEnergyBox (ε d : ℝ) : ℝ :=
  if |d| < ε then (2 * ε)⁻¹ else 0

/-- Cartesian two-particle phase space at finite energy regulator, integrated against a
nonnegative angular weight. The spatial four-momentum constraint uses the pushforward
of the residual zero Dirac measure under the inverse affine reflection. -/
noncomputable def labCartesianPhaseSpaceBox (M E ε : ℝ) (W : V3 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q : V3, ∫⁻ p : V3,
    ENNReal.ofReal ((2 * Real.pi) ^ 4 *
      labEnergyBox ε (‖q‖ + labCartesianTargetEnergy M p - (E + M)) /
      (((2 * Real.pi) ^ 3 * (2 * ‖q‖)) *
        ((2 * Real.pi) ^ 3 * (2 * labCartesianTargetEnergy M p)))) *
      W (‖q‖⁻¹ • q)
    ∂(Measure.map (fun r : V3 => EuclideanSpace.single 2 E - q - r) (Measure.dirac 0))

private theorem lab_half_angle_sq_bounds (ω : V3) (hω : ‖ω‖ = 1) :
    0 ≤ labHalfAngleSq ω ∧ labHalfAngleSq ω ≤ 1 := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single 2 (1 : ℝ)) ω
  have hc : |ω 2| ≤ 1 := by
    simpa [EuclideanSpace.inner_single_left, PiLp.norm_single, hω] using h
  have hLow := (abs_le.mp hc).1
  have hHigh := (abs_le.mp hc).2
  unfold labHalfAngleSq
  constructor <;> linarith

private theorem lab_cartesian_recoil_energy_eq (M E x : ℝ) (ω : V3) (hω : ‖ω‖ = 1) :
    labCartesianTargetEnergy M (EuclideanSpace.single 2 E - x • ω) =
      labRecoilEnergy M E (labHalfAngleSq ω) x := by
  unfold labCartesianTargetEnergy labRecoilEnergy labHalfAngleSq
  rw [norm_sub_sq_real, PiLp.norm_single, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    EuclideanSpace.inner_single_left, norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs]
  congr 1
  simp only [starRingEnd_apply, star_trivial] <;> ring

private theorem lab_energy_box_measurable (ε : ℝ) : Measurable (labEnergyBox ε) := by
  unfold labEnergyBox
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const measurable_const

private theorem lab_radial_weight_continuous (M E s : ℝ) (hM : 0 < M)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Continuous (labRadialWeight M E s) := by
  have hDen : Continuous (fun x => 16 * Real.pi ^ 2 * labRecoilEnergy M E s x) := by
    unfold labRecoilEnergy
    fun_prop
  exact continuous_id.div hDen fun x =>
    (mul_pos (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2)
      (labRecoilEnergy_pos (E := E) hM hs0 hs1 x)).ne'

private theorem lab_radial_window_measurable (M E s ε : ℝ) :
    MeasurableSet {x : ℝ | 0 < x ∧ |labEnergyDefect M E s x| < ε} := by
  have hD : Measurable (fun x : ℝ => |labEnergyDefect M E s x|) := by
    unfold labEnergyDefect labRecoilEnergy
    fun_prop
  have hS : {x : ℝ | 0 < x ∧ |labEnergyDefect M E s x| < ε} =
      Ioi (0 : ℝ) ∩ {x : ℝ | |labEnergyDefect M E s x| < ε} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_Ioi]
  rw [hS]
  exact measurableSet_Ioi.inter (measurableSet_lt hD measurable_const)

private theorem lab_lintegral_energy_box (M E s ε : ℝ) (hM : 0 < M) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hε : 0 < ε) :
    (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (labEnergyBox ε (labEnergyDefect M E s x) * labRadialWeight M E s x)) =
      ENNReal.ofReal (labPhaseSpaceBox M E s ε) := by
  let window : Set ℝ := {x | 0 < x ∧ |labEnergyDefect M E s x| < ε}
  let D : Set ℝ := {x | |labEnergyDefect M E s x| < ε}
  have hD : MeasurableSet D := by
    refine measurableSet_lt ?_ measurable_const
    unfold labEnergyDefect labRecoilEnergy
    fun_prop
  have hC : 0 ≤ (2 * ε)⁻¹ := by positivity
  have hWin : window = Ioi (0 : ℝ) ∩ D := by
    ext x
    simp only [window, D, mem_setOf_eq, mem_inter_iff, mem_Ioi]
  have hCont := lab_radial_weight_continuous M E s hM hs0 hs1
  have hSubset : window ⊆ Icc 0 (E + M + ε) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hUpper := (abs_lt.mp hx.2).2
    unfold labEnergyDefect at hUpper
    exact ⟨hx0.le, by linarith [labRecoilEnergy_pos (E := E) hM hs0 hs1 x]⟩
  have hInt : IntegrableOn (labRadialWeight M E s) window :=
    (hCont.continuousOn.integrableOn_compact isCompact_Icc).mono_set hSubset
  have hNN : 0 ≤ᵐ[volume.restrict window] labRadialWeight M E s := by
    filter_upwards [ae_restrict_mem (lab_radial_window_measurable M E s ε)] with x hx
    have hx0 : 0 < x := hx.1
    unfold labRadialWeight
    exact div_nonneg hx0.le
      (mul_nonneg (by positivity) (labRecoilEnergy_pos (E := E) hM hs0 hs1 x).le)
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), D.indicator
        (fun x => ENNReal.ofReal ((2 * ε)⁻¹ * labRadialWeight M E s x)) x := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x _
      by_cases hx : x ∈ D
      · have hInside : |labEnergyDefect M E s x| < ε := hx
        rw [Set.indicator_of_mem hx]
        simp [labEnergyBox, hInside]
      · have hOutside : ¬ |labEnergyDefect M E s x| < ε := hx
        rw [Set.indicator_of_notMem hx]
        simp [labEnergyBox, hOutside]
    _ = ∫⁻ x in window, ENNReal.ofReal ((2 * ε)⁻¹ * labRadialWeight M E s x) := by
      rw [lintegral_indicator hD, Measure.restrict_restrict hD, hWin, inter_comm D (Ioi (0 : ℝ))]
    _ = ENNReal.ofReal ((2 * ε)⁻¹) *
        ∫⁻ x in window, ENNReal.ofReal (labRadialWeight M E s x) := by
      rw [← lintegral_const_mul _ hCont.measurable.ennreal_ofReal]
      apply lintegral_congr
      intro x
      exact ENNReal.ofReal_mul hC
    _ = _ := by
      change _ = ENNReal.ofReal ((2 * ε)⁻¹ * ∫ x in window, labRadialWeight M E s x)
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN, ← ENNReal.ofReal_mul hC]

/-- At positive regulator, exact elimination of the spatial recoil and spherical
disintegration give the existing radial box as the angular density of Cartesian phase space. -/
theorem lab_cartesian_phase_space_box_eq_radial (M E ε : ℝ) (hM : 0 < M) (hε : 0 < ε)
    (W : V3 → ℝ≥0∞) (hW : Measurable W) :
    labCartesianPhaseSpaceBox M E ε W =
      ∫⁻ ω, (ENNReal.ofReal (labPhaseSpaceBox M E (labHalfAngleSq ω) ε)) * W ω
        ∂sphereMeasure := by
  let K (q p : V3) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 * Real.pi) ^ 4 *
      labEnergyBox ε (‖q‖ + labCartesianTargetEnergy M p - (E + M)) /
      (((2 * Real.pi) ^ 3 * (2 * ‖q‖)) *
        ((2 * Real.pi) ^ 3 * (2 * labCartesianTargetEnergy M p)))) * W (‖q‖⁻¹ • q)
  let R (q : V3) := EuclideanSpace.single 2 E - q
  have hEliminate : labCartesianPhaseSpaceBox M E ε W = ∫⁻ q, K q (R q) := by
    unfold labCartesianPhaseSpaceBox
    apply lintegral_congr
    intro q
    rw [Measure.map_dirac' (by fun_prop), lintegral_dirac]
    simp only [K, R, sub_zero]
  have hDefect : Measurable (fun q : V3 => ‖q‖ + labCartesianTargetEnergy M (R q) - (E + M)) := by
    unfold labCartesianTargetEnergy R
    fun_prop
  have hK : Measurable (fun q => K q (R q)) := by
    dsimp only [K]
    refine Measurable.mul ?_ (hW.comp (by fun_prop))
    apply Measurable.ennreal_ofReal
    refine (measurable_const.mul ((lab_energy_box_measurable ε).comp hDefect)).div ?_
    unfold labCartesianTargetEnergy R
    fun_prop
  rw [hEliminate, lintegral_eq_sphereMeasure_radial _ hK]
  apply lintegral_congr_ae
  filter_upwards [ae_sphereMeasure_norm] with ω hω
  let s := labHalfAngleSq ω
  obtain ⟨hs0, hs1⟩ := lab_half_angle_sq_bounds ω hω
  have hRadial (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (x ^ 2) * K (x • ω) (R (x • ω)) =
        ENNReal.ofReal (labEnergyBox ε (labEnergyDefect M E s x) * labRadialWeight M E s x) *
          W ω := by
    have hx0 : 0 < x := hx
    have hNorm : ‖x • ω‖ = x := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hx0, hω]
    have hDirection : ‖x • ω‖⁻¹ • (x • ω) = ω := by
      rw [hNorm, smul_smul, inv_mul_cancel₀ hx0.ne', one_smul]
    have hEnergy : labCartesianTargetEnergy M (R (x • ω)) = labRecoilEnergy M E s x :=
      lab_cartesian_recoil_energy_eq M E x ω hω
    unfold K
    rw [hDirection, hNorm, hEnergy, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg x)]
    apply congrArg (fun a : ℝ => ENNReal.ofReal a * W ω)
    unfold labEnergyDefect labRadialWeight
    have hRecoil : labRecoilEnergy M E s x ≠ 0 := (labRecoilEnergy_pos (E := E) hM hs0 hs1 x).ne'
    field_simp [Real.pi_ne_zero, hx0.ne', hRecoil]
    <;> ring
  have hMeas : Measurable (fun x =>
      ENNReal.ofReal (labEnergyBox ε (labEnergyDefect M E s x) * labRadialWeight M E s x)) := by
    apply Measurable.ennreal_ofReal
    refine ((lab_energy_box_measurable ε).comp ?_).mul ?_
    · unfold labEnergyDefect labRecoilEnergy
      fun_prop
    · unfold labRadialWeight labRecoilEnergy
      fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hRadial, lintegral_mul_const _ hMeas,
    lab_lintegral_energy_box M E s ε hM hs0 hs1 hε]

/-- The laboratory radial box density has a direction-independent upper bound for
`0 < ε ≤ M/2`, including the forward and backward directions. -/
theorem lab_phase_space_box_uniform_bound (M E s ε : ℝ) (hM : 0 < M) (hE : 0 < E)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) (hSmall : ε ≤ M / 2) :
    labPhaseSpaceBox M E s ε ≤
      (E + 2 * M) / (16 * Real.pi ^ 2 * M) * ((2 * E + 3 * M) / M) := by
  let A := E + M
  let B := M + 2 * E * s
  let C := (E + 2 * M) / (16 * Real.pi ^ 2 * M)
  let L := (2 * E + 3 * M) / M
  let x₀ := labDefectInverse M E s 0
  let window : Set ℝ := {x | 0 < x ∧ |labEnergyDefect M E s x| < ε}
  let I := Icc (x₀ - ε * L) (x₀ + ε * L)
  have hB : M ≤ B := le_add_of_nonneg_right (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hx₀ : 0 < x₀ := by
    dsimp only [x₀]
    rw [labDefectInverse_zero hM hE hs0]
    positivity
  have hZero : labEnergyDefect M E s x₀ = 0 :=
    labEnergyDefect_inverse hM hE.le hs0 hs1 (neg_lt_zero.mpr hM)
  have hR₀ : labRecoilEnergy M E s x₀ = A - x₀ := by
    unfold labEnergyDefect at hZero
    dsimp only [A]
    linarith
  have hSquare₀ := labRecoilEnergy_sq (E := E) hM hs0 hs1 x₀
  rw [hR₀] at hSquare₀
  dsimp only [A] at hSquare₀
  have hWindow : window ⊆ I := by
    intro x hx
    let y := labEnergyDefect M E s x
    have hy : |y| < ε := hx.2
    have hRy : labRecoilEnergy M E s x = A + y - x := by
      dsimp [A, y, labEnergyDefect]
      ring
    have hSquare := labRecoilEnergy_sq (M := M) (E := E) (s := s) hM hs0 hs1 x
    rw [hRy] at hSquare
    dsimp only [A] at hSquare
    -- Subtract the two squared on-shell relations before bounding the box width.
    have hDiff : (x - x₀) * (2 * (B + y)) = y * (2 * (A - x₀) + y) := by
      dsimp only [A, B]
      linear_combination hSquare₀ - hSquare
    have hDen : M ≤ 2 * (B + y) := by linarith [(abs_lt.mp hy).1]
    have hNum : |2 * (A - x₀) + y| ≤ 2 * E + 3 * M := by
      calc
        _ ≤ |2 * (A - x₀)| + |y| := abs_add_le _ _
        _ ≤ _ := by
          have hPos : 0 ≤ 2 * (A - x₀) := by
            rw [← hR₀]
            exact mul_nonneg (by norm_num) (labRecoilEnergy_pos (E := E) hM hs0 hs1 x₀).le
          rw [abs_of_nonneg hPos]
          dsimp [A]
          linarith
    have hDist : |x - x₀| * M ≤ ε * (2 * E + 3 * M) := calc
      _ ≤ |x - x₀| * (2 * (B + y)) := mul_le_mul_of_nonneg_left hDen (abs_nonneg _)
      _ = |y| * |2 * (A - x₀) + y| := by
        simpa only [abs_mul, abs_of_nonneg (hM.le.trans hDen)] using congrArg abs hDiff
      _ ≤ _ := mul_le_mul hy.le hNum (abs_nonneg _) hε.le
    have hClose : |x - x₀| ≤ ε * L := by
      dsimp only [L]
      rw [← mul_div_assoc, le_div_iff₀ hM]
      exact hDist
    obtain ⟨hLo, hHi⟩ := abs_le.mp hClose
    exact ⟨by linarith, by linarith⟩
  have hWeight : ∀ x ∈ window, labRadialWeight M E s x ≤ C := by
    intro x hx
    have hPos := labRecoilEnergy_pos (E := E) hM hs0 hs1 x
    have hMass : M ≤ labRecoilEnergy M E s x := by
      rw [← sq_le_sq₀ hM.le hPos.le, labRecoilEnergy_sq hM hs0 hs1,
        labRecoil_radicand_eq]
      have hAngle : 0 ≤ 4 * E ^ 2 * s * (1 - s) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hs1)
      linarith [sq_nonneg (x - E * (1 - 2 * s))]
    have hX : x ≤ E + 2 * M := by
      have hy := (abs_lt.mp hx.2).2
      unfold labEnergyDefect at hy
      linarith
    unfold labRadialWeight C
    calc
      _ ≤ (E + 2 * M) / (16 * Real.pi ^ 2 * labRecoilEnergy M E s x) :=
        div_le_div_of_nonneg_right hX (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hMass (by positivity))
  have hMeas : MeasurableSet window := lab_radial_window_measurable M E s ε
  have hWeightCont := lab_radial_weight_continuous M E s hM hs0 hs1
  have hWeightInt : IntegrableOn (labRadialWeight M E s) window :=
    (hWeightCont.continuousOn.integrableOn_compact isCompact_Icc).mono_set hWindow
  have hConstInt : IntegrableOn (fun _ : ℝ => C) I :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hIntegral : (∫ x in window, labRadialWeight M E s x) ≤ 2 * ε * L * C := calc
    _ ≤ ∫ _ in window, C :=
      setIntegral_mono_on hWeightInt (hConstInt.mono_set hWindow) hMeas hWeight
    _ ≤ ∫ _ in I, C :=
      setIntegral_mono_set hConstInt (Eventually.of_forall fun _ => hC)
        (Eventually.of_forall fun _ hx => hWindow hx)
    _ = _ := by
      have hI : x₀ - ε * L ≤ x₀ + ε * L := by linarith [mul_pos hε hL]
      rw [setIntegral_const, Real.volume_real_Icc_of_le hI]
      simp only [smul_eq_mul]
      ring
  change (2 * ε)⁻¹ * (∫ x in window, labRadialWeight M E s x) ≤ C * L
  calc
    _ ≤ (2 * ε)⁻¹ * (2 * ε * L * C) :=
      mul_le_mul_of_nonneg_left hIntegral (by positivity)
    _ = _ := by field_simp [hε.ne'] <;> ring

/-- The spatially constrained Cartesian phase space converges against every measurable
nonnegative angular weight of finite surface integral to the recoil density on the sphere. -/
theorem lab_cartesian_phase_space_box_tendsto (M E : ℝ) (hM : 0 < M) (hE : 0 < E)
    (W : V3 → ℝ≥0∞) (hW : Measurable W) (hInt : (∫⁻ ω, W ω ∂sphereMeasure) ≠ ∞) :
    Tendsto (fun ε => labCartesianPhaseSpaceBox M E ε W) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, ENNReal.ofReal ((E / (1 + 2 * E * labHalfAngleSq ω / M)) ^ 2 /
        (16 * Real.pi ^ 2 * M * E)) * W ω ∂sphereMeasure)) := by
  let C := (E + 2 * M) / (16 * Real.pi ^ 2 * M) * ((2 * E + 3 * M) / M)
  let density (ε : ℝ) (ω : V3) := ENNReal.ofReal (labPhaseSpaceBox M E (labHalfAngleSq ω) ε)
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε :=
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) from eventually_mem_nhdsWithin)
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ M / 2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by positivity))
  have hMeas (ε : ℝ) (hε : 0 < ε) : AEMeasurable (density ε) sphereMeasure := by
    let K (ω : V3) (x : ℝ) :=
      ENNReal.ofReal (labEnergyBox ε (labEnergyDefect M E (labHalfAngleSq ω) x) *
        labRadialWeight M E (labHalfAngleSq ω) x)
    have hK : Measurable (Function.uncurry K) := by
      unfold Function.uncurry K
      apply Measurable.ennreal_ofReal
      refine ((lab_energy_box_measurable ε).comp ?_).mul ?_
      · unfold labEnergyDefect labRecoilEnergy labHalfAngleSq
        fun_prop
      · unfold labRadialWeight labRecoilEnergy labHalfAngleSq
        fun_prop
    refine (hK.lintegral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).aemeasurable.congr ?_
    filter_upwards [ae_sphereMeasure_norm] with ω hω
    obtain ⟨hs0, hs1⟩ := lab_half_angle_sq_bounds ω hω
    exact lab_lintegral_energy_box M E (labHalfAngleSq ω) ε hM hs0 hs1 hε
  have hLim :
      Tendsto (fun ε => ∫⁻ ω, density ε ω * W ω ∂sphereMeasure) (𝓝[>] 0)
        (𝓝 (∫⁻ ω, ENNReal.ofReal ((E / (1 + 2 * E * labHalfAngleSq ω / M)) ^ 2 /
          (16 * Real.pi ^ 2 * M * E)) * W ω ∂sphereMeasure)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun ω => ENNReal.ofReal C * W ω)
      ?_ ?_ ?_ ?_
    · exact hε.mono fun ε hε => (hMeas ε hε).mul hW.aemeasurable
    · filter_upwards [hε, hSmall] with ε hε hSmall
      filter_upwards [ae_sphereMeasure_norm] with ω hω
      obtain ⟨hs0, hs1⟩ := lab_half_angle_sq_bounds ω hω
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (lab_phase_space_box_uniform_bound M E _ ε hM hE hs0 hs1
          hε hSmall)) (W ω)
    · rw [lintegral_const_mul _ hW]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hInt
    · filter_upwards [ae_sphereMeasure_norm, ae_lt_top hW hInt] with ω hω hFin
      obtain ⟨hs0, hs1⟩ := lab_half_angle_sq_bounds ω hω
      exact ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal (lab_two_body_phase_space M E _ hM hE hs0 hs1))
        (Or.inr hFin.ne)
  refine hLim.congr' ?_
  exact hε.mono fun ε hε => (lab_cartesian_phase_space_box_eq_radial M E ε hM hε W hW).symm

end Coelestis.NuclearPhysics
