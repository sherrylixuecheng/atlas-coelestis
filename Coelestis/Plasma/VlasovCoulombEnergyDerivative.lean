import Coelestis.Plasma.VlasovChargedEnergyExhaustion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# PL-109 · Time derivative of the three-dimensional Coulomb self-energy

The double integral uses the actual kernel `1 / ‖x-y‖` and unrestricted
Lebesgue volume. A uniform density bound on one common compact ball
allows the singularity to be dominated by a locally integrable kernel.
The mixed double integrals are then absolutely convergent and symmetric.

For a local time family with uniformly bounded density and time derivative,
differentiation under the integral and exchange of the two spatial arguments
give the potential paired with the time derivative of density. The model
allows signed densities and nonzero net charge. It uses the PL-97 Coulomb
normalization. The field-energy consequence additionally uses the classical
spatial differential hypotheses of PL-107. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Coelestis.Plasma

/-- The unregularized mixed Coulomb integrand for two signed densities. -/
noncomputable def vlasovCoulombPairIntegrand (ρ σ : VlasovVelocity3 → ℝ)
    (p : VlasovVelocity3 × VlasovVelocity3) : ℝ :=
  ρ p.1 * σ p.2 * ‖p.1 - p.2‖⁻¹

/-- Half the actual three-dimensional Coulomb double integral. -/
noncomputable def vlasovCoulombSelfEnergy (ρ : VlasovVelocity3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, vlasovCoulombPairIntegrand ρ ρ p ∂(volume.prod volume)

private abbrev ChargePair := VlasovVelocity3 × VlasovVelocity3

private noncomputable def coulombOnContactBall (S : ℝ) : ChargePair → ℝ :=
  (closedBall (0 : VlasovVelocity3) S ×ˢ closedBall (0 : VlasovVelocity3) S).indicator
    (fun p => ‖p.1 - p.2‖⁻¹)

private theorem coulomb_local_inv_integrable (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : VlasovVelocity3 => ‖x‖⁻¹) (ball 0 R) := by
  have h2 := (vlasov_coulomb_kernel_ball R hR).1
  have h1 : IntegrableOn (fun _ : VlasovVelocity3 => (1 : ℝ)) (ball 0 R) :=
    integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne
  refine (h1.add h2).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  change ‖x‖⁻¹ ≤ 1 + (‖x‖ ^ 2)⁻¹
  rw [← inv_pow]
  nlinarith [sq_nonneg (‖x‖⁻¹ - 1 / 2)]

private theorem coulomb_compact_pair_majorant (S : ℝ) (hS : 0 ≤ S) :
    Integrable (coulombOnContactBall S) (volume.prod volume) := by
  let K := closedBall (0 : VlasovVelocity3) S
  let μ : Measure VlasovVelocity3 := volume.restrict K
  let R := 2 * S + 1
  let f := (ball (0 : VlasovVelocity3) R).indicator (fun z => ‖z‖⁻¹)
  have hK : MeasurableSet K := measurableSet_closedBall
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_ball).mpr (coulomb_local_inv_integrable R (by dsimp [R]; linarith))
  have hf0 (z : VlasovVelocity3) : 0 ≤ f z := indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) z
  have hSections (x : VlasovVelocity3) (hx : x ∈ K) :
      Integrable (fun y => ‖x - y‖⁻¹) μ ∧
        (∫ y, ‖‖x - y‖⁻¹‖ ∂μ) ≤ ∫ z, f z := by
    have hEq : ∀ᵐ y ∂μ, f (y - x) = ‖x - y‖⁻¹ := by
      filter_upwards [ae_restrict_mem (μ := volume) hK] with y hy
      have hx' : ‖x‖ ≤ S := mem_closedBall_zero_iff.mp hx
      have hy' : ‖y‖ ≤ S := mem_closedBall_zero_iff.mp hy
      have hdist : ‖y - x‖ < R := by
        have h := norm_sub_le y x
        dsimp [R]
        linarith
      simp only [f, indicator_of_mem (mem_ball_zero_iff.mpr hdist), norm_sub_rev y x]
    have hComp := hf.comp_sub_right x
    refine ⟨hComp.restrict.congr hEq, ?_⟩
    calc
      _ = ∫ y, f (y - x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hEq] with y hy
        rw [hy, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      _ ≤ ∫ y, f (y - x) := by
        exact setIntegral_le_integral hComp (.of_forall fun _ => hf0 _)
      _ = ∫ z, f z := integral_sub_right_eq_self f x
  have hKernel : Measurable (fun p : ChargePair => ‖p.1 - p.2‖⁻¹) := by fun_prop
  change Integrable ((K ×ˢ K).indicator (fun p : ChargePair => ‖p.1 - p.2‖⁻¹)) (volume.prod volume)
  rw [integrable_indicator_iff (hK.prod hK), IntegrableOn, ← Measure.prod_restrict]
  change Integrable (fun p : ChargePair => ‖p.1 - p.2‖⁻¹) (μ.prod μ)
  rw [integrable_prod_iff hKernel.aestronglyMeasurable]
  constructor
  · exact (ae_restrict_mem (μ := volume) hK).mono fun x hx => (hSections x hx).1
  · refine (integrable_const (∫ z, f z)).mono' hKernel.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem (μ := volume) hK] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hSections x hx).2

private theorem coulomb_pair_measurable {ρ σ : VlasovVelocity3 → ℝ}
    (hρ : Measurable ρ) (hσ : Measurable σ) : Measurable (vlasovCoulombPairIntegrand ρ σ) := by
  unfold vlasovCoulombPairIntegrand
  fun_prop

private theorem coulomb_pair_bound (ρ σ : VlasovVelocity3 → ℝ) (S M : ℝ)
    (hBound : ∀ x, |ρ x| ≤ M ∧ |σ x| ≤ M)
    (hSupp : ∀ x, S < ‖x‖ → ρ x = 0 ∧ σ x = 0) (p : ChargePair) :
    ‖vlasovCoulombPairIntegrand ρ σ p‖ ≤ M ^ 2 * coulombOnContactBall S p := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ((hBound p.1).1)
  by_cases hx : ‖p.1‖ ≤ S
  · by_cases hy : ‖p.2‖ ≤ S
    · have hp : p ∈ closedBall (0 : VlasovVelocity3) S ×ˢ closedBall (0 : VlasovVelocity3) S :=
        ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hy⟩
      have hk : 0 ≤ ‖p.1 - p.2‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      rw [vlasovCoulombPairIntegrand, coulombOnContactBall, indicator_of_mem hp, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg hk, pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((hBound p.1).1) ((hBound p.2).2)
        (abs_nonneg _) hM) hk
    · have hp : p ∉ closedBall (0 : VlasovVelocity3) S ×ˢ closedBall (0 : VlasovVelocity3) S :=
        fun h => hy (mem_closedBall_zero_iff.mp h.2)
      simp [vlasovCoulombPairIntegrand, coulombOnContactBall, indicator_of_notMem hp,
        (hSupp p.2 (lt_of_not_ge hy)).2]
  · have hp : p ∉ closedBall (0 : VlasovVelocity3) S ×ˢ closedBall (0 : VlasovVelocity3) S :=
      fun h => hx (mem_closedBall_zero_iff.mp h.1)
    simp [vlasovCoulombPairIntegrand, coulombOnContactBall, indicator_of_notMem hp,
      (hSupp p.1 (lt_of_not_ge hx)).1]

private theorem coulomb_pair_potential (ρ σ : VlasovVelocity3 → ℝ) (x : VlasovVelocity3) :
    (∫ y, vlasovCoulombPairIntegrand ρ σ (x, y)) = ρ x * vlasovCoulombPotentialOfDensity σ x := by
  rw [vlasovCoulombPotentialOfDensity, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by simp [vlasovCoulombPairIntegrand, mul_assoc]

private theorem coulomb_pair_swap (ρ σ : VlasovVelocity3 → ℝ) :
    (∫ p, vlasovCoulombPairIntegrand ρ σ p ∂(volume.prod volume)) =
      ∫ p, vlasovCoulombPairIntegrand σ ρ p ∂(volume.prod volume) := by
  rw [← integral_prod_swap (vlasovCoulombPairIntegrand σ ρ)]
  apply integral_congr_ae
  exact .of_forall fun p => by
    simp only [vlasovCoulombPairIntegrand, Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1]
    ring

/-- Bounded signed densities on a common compact ball have absolutely
convergent Coulomb pairings and satisfy the product-to-potential identity. -/
theorem vlasov_bounded_charge_coulomb_pairing (ρ σ : VlasovVelocity3 → ℝ) (S M : ℝ)
    (hS : 0 ≤ S) (hρ : Measurable ρ) (hσ : Measurable σ)
    (hBound : ∀ x, |ρ x| ≤ M ∧ |σ x| ≤ M)
    (hSupp : ∀ x, S < ‖x‖ → ρ x = 0 ∧ σ x = 0) :
    Integrable (vlasovCoulombPairIntegrand ρ σ) (volume.prod volume) ∧
      Integrable (fun x => ρ x * vlasovCoulombPotentialOfDensity σ x) ∧
      (∫ p, vlasovCoulombPairIntegrand ρ σ p ∂(volume.prod volume)) =
        ∫ x, ρ x * vlasovCoulombPotentialOfDensity σ x := by
  have hf := ((coulomb_compact_pair_majorant S hS).const_mul (M ^ 2)).mono'
    (coulomb_pair_measurable hρ hσ).aestronglyMeasurable
    (.of_forall (coulomb_pair_bound ρ σ S M hBound hSupp))
  refine ⟨hf, ?_, ?_⟩
  · simpa only [coulomb_pair_potential] using hf.integral_prod_left
  · simpa only [coulomb_pair_potential] using integral_prod _ hf

/-- At a time with uniformly controlled local density and time derivative,
differentiate the actual Coulomb self-energy and exchange the two mixed terms. -/
theorem vlasov_compact_charge_coulomb_selfEnergy_hasDerivAt
    (ρ ρt : ℝ → VlasovVelocity3 → ℝ) (t δ S M : ℝ)
    (hδ : 0 < δ) (hS : 0 ≤ S)
    (hMeas : ∀ s ∈ ball t δ, Measurable (ρ s))
    (hMeasDeriv : Measurable (ρt t))
    (hBound : ∀ s ∈ ball t δ, ∀ x, |ρ s x| ≤ M ∧ |ρt s x| ≤ M)
    (hSupp : ∀ s ∈ ball t δ, ∀ x, S < ‖x‖ → ρ s x = 0)
    (hDeriv : ∀ s ∈ ball t δ, ∀ x, HasDerivAt (fun u => ρ u x) (ρt s x) s) :
    HasDerivAt (fun s => vlasovCoulombSelfEnergy (ρ s))
      (∫ x, vlasovCoulombPotentialOfDensity (ρ t) x * ρt t x) t := by
  let μ : Measure ChargePair := volume.prod volume
  let F (s : ℝ) := vlasovCoulombPairIntegrand (ρ s) (ρ s)
  let L (s : ℝ) := vlasovCoulombPairIntegrand (ρt s) (ρ s)
  let H (s : ℝ) := vlasovCoulombPairIntegrand (ρ s) (ρt s)
  let G (s : ℝ) (p : ChargePair) := L s p + H s p
  have ht : t ∈ ball t δ := mem_ball_self hδ
  have hTimeNbhd : ball t δ ∈ 𝓝 t := ball_mem_nhds _ hδ
  have hSuppD (s : ℝ) (hs : s ∈ ball t δ) (x : VlasovVelocity3) (hx : S < ‖x‖) :
      ρt s x = 0 := by
    have hZero : (fun u => ρ u x) =ᶠ[𝓝 s] (fun _ : ℝ => (0 : ℝ)) :=
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds hs)).mono (fun u hu => hSupp u hu x hx)
    exact (hDeriv s hs x).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hZero)
  have hFmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    (eventually_mem_set.mpr hTimeNbhd).mono
      fun s hs => (coulomb_pair_measurable (hMeas s hs) (hMeas s hs)).aestronglyMeasurable
  have hFint : Integrable (F t) μ :=
    (vlasov_bounded_charge_coulomb_pairing (ρ t) (ρ t) S M hS (hMeas t ht) (hMeas t ht)
      (fun x => ⟨(hBound t ht x).1, (hBound t ht x).1⟩) (fun x hx => ⟨hSupp t ht x hx, hSupp t ht x hx⟩)).1
  have hGmeas : AEStronglyMeasurable (G t) μ :=
    ((coulomb_pair_measurable hMeasDeriv (hMeas t ht)).add
      (coulomb_pair_measurable (hMeas t ht) hMeasDeriv)).aestronglyMeasurable
  have hLim : ∀ᵐ p ∂μ, ∀ s ∈ ball t δ, ‖G s p‖ ≤ (2 * M ^ 2) * coulombOnContactBall S p := by
    refine .of_forall fun p s hs => ?_
    have hL := coulomb_pair_bound (ρt s) (ρ s) S M
      (fun x => ⟨(hBound s hs x).2, (hBound s hs x).1⟩)
      (fun x hx => ⟨hSuppD s hs x hx, hSupp s hs x hx⟩) p
    have hH := coulomb_pair_bound (ρ s) (ρt s) S M (hBound s hs)
      (fun x hx => ⟨hSupp s hs x hx, hSuppD s hs x hx⟩) p
    calc
      ‖G s p‖ ≤ ‖L s p‖ + ‖H s p‖ := norm_add_le _ _
      _ ≤ M ^ 2 * coulombOnContactBall S p + M ^ 2 * coulombOnContactBall S p :=
        add_le_add hL hH
      _ = _ := by ring
  have hDiff : ∀ᵐ p ∂μ, ∀ s ∈ ball t δ, HasDerivAt (fun u => F u p) (G s p) s := by
    refine .of_forall fun p s hs => ?_
    have hd := ((hDeriv s hs p.1).mul (hDeriv s hs p.2)).mul_const (‖p.1 - p.2‖⁻¹)
    have hGval : G s p =
        (ρt s p.1 * ρ s p.2 + ρ s p.1 * ρt s p.2) * ‖p.1 - p.2‖⁻¹ := by
      dsimp only [G, L, H, vlasovCoulombPairIntegrand]
      ring
    rw [hGval]
    exact hd
  have hMajor := (coulomb_compact_pair_majorant S hS).const_mul (2 * M ^ 2)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hTimeNbhd
    hFmeas hFint hGmeas hLim hMajor hDiff).2.const_mul (1 / 2 : ℝ)
  have hL := vlasov_bounded_charge_coulomb_pairing (ρt t) (ρ t) S M hS hMeasDeriv (hMeas t ht)
    (fun x => ⟨(hBound t ht x).2, (hBound t ht x).1⟩)
    (fun x hx => ⟨hSuppD t ht x hx, hSupp t ht x hx⟩)
  have hH := vlasov_bounded_charge_coulomb_pairing (ρ t) (ρt t) S M hS (hMeas t ht) hMeasDeriv
    (hBound t ht) (fun x hx => ⟨hSupp t ht x hx, hSuppD t ht x hx⟩)
  have hHalf : (1 / 2 : ℝ) * (∫ p, G t p ∂μ) =
      ∫ x, vlasovCoulombPotentialOfDensity (ρ t) x * ρt t x := by
    have hLt : Integrable (L t) μ := hL.1
    have hHt : Integrable (H t) μ := hH.1
    rw [show G t = fun p => L t p + H t p from rfl, integral_add hLt hHt]
    change (1 / 2 : ℝ) * ((∫ p, vlasovCoulombPairIntegrand (ρt t) (ρ t) p ∂μ) +
      ∫ p, vlasovCoulombPairIntegrand (ρ t) (ρt t) p ∂μ) = _
    rw [← coulomb_pair_swap (ρt t) (ρ t), hL.2.2]
    simp_rw [mul_comm (ρt t _)]
    ring
  rw [hHalf] at h
  exact h

/-- The same derivative holds for the actual squared field energy when the
classical spatial hypotheses of cutoff exhaustion hold near the time. -/
theorem vlasov_compact_charge_coulomb_fieldEnergy_hasDerivAt
    (ρ : ℝ → VlasovVelocity3 → ℝ) (t S D : ℝ) (hS : 0 ≤ S)
    (hTime : HasDerivAt (fun s => vlasovCoulombSelfEnergy (ρ s)) D t)
    (hSpatial : ∀ᶠ s in 𝓝 t,
      Integrable (vlasovCoulombPairIntegrand (ρ s) (ρ s)) (volume.prod volume) ∧
      Integrable (ρ s) ∧ (∀ᵐ x ∂volume, S < ‖x‖ → ρ s x = 0) ∧
      ContDiff ℝ 1 (vlasovCoulombPotentialOfDensity (ρ s)) ∧
      ContDiff ℝ 1 (vlasovCoulombFieldOfDensity (ρ s)) ∧
      (∀ x i, fderiv ℝ (vlasovCoulombPotentialOfDensity (ρ s)) x
        (EuclideanSpace.single i 1) = -vlasovCoulombFieldOfDensity (ρ s) x i) ∧
      (∀ᵐ x ∂volume, (∑ i : Fin 3, fderiv ℝ
        (fun y => vlasovCoulombFieldOfDensity (ρ s) y i) x (EuclideanSpace.single i 1)) =
        (4 * Real.pi) * ρ s x)) :
    HasDerivAt (fun s =>
      (8 * Real.pi)⁻¹ * ∫ x, ‖vlasovCoulombFieldOfDensity (ρ s) x‖ ^ 2) D t := by
  apply hTime.congr_of_eventuallyEq
  filter_upwards [hSpatial] with s hs
  obtain ⟨hPair, hρ, hSupp, hContPotential, hContField, hGradient, hGauss⟩ := hs
  have hSpatialEq := (vlasov_compact_charge_coulomb_energy (ρ s) S hS hρ hSupp
    hContPotential hContField hGradient hGauss).2.2
  change (8 * Real.pi)⁻¹ * (∫ x, ‖vlasovCoulombFieldOfDensity (ρ s) x‖ ^ 2) =
    vlasovCoulombSelfEnergy (ρ s)
  rw [hSpatialEq, vlasovCoulombSelfEnergy, integral_prod _ hPair]
  simp_rw [coulomb_pair_potential, mul_comm (ρ s _)]
  field_simp [Real.pi_ne_zero]
  ring

end Coelestis.Plasma
