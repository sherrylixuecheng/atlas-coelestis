import Coelestis.Microstructure.MullinsSekerkaHarmonicChartTrace

/-!
# MK-12 · Actual first-order Gibbs–Thomson trace for harmonic mixtures

The joint one-sided quasistatic exterior field for Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, uses the
calibrated kernel of each harmonic homogeneous polynomial in the
finite shape. At the displaced interface all amplitude factors equal
one to zeroth order, and the radial base derivative acts on the sum
height. The chart Hessian trace gives the same degree-dependent
curvature coefficient on the right side of Gibbs–Thomson. Their
difference has derivative zero in every orthonormal chart.

This uses one fixed reference sphere and a finite mixture of degrees
at least two. It verifies first-order boundary matching for the same
kernel construction as the joint velocity theorem. It does not
require an exact finite-amplitude boundary match or an infinite sum.
The harmonic sector definitions are from Apache-2.0
`gleason-theorem-lean` at commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped BigOperators

namespace Coelestis.Microstructure

/-- Gibbs–Thomson residual evaluated on the single displaced interface
of the calibrated finite harmonic mixture. -/
noncomputable def mullinsSekerkaMixedGibbsThomsonResidual {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3) (e : ℝ) : ℝ :=
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  let height := fun x y => ∑ i ∈ modes, H i x y
  let r := R + e * height 0 0
  let base := mullinsSekerkaRadialField Δ Γ R r
  (base + ∑ i ∈ modes, (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base) * H i 0 0) -
    Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * height x y)

open private mixedAmplitude mixedAmplitude_jet mixedSectoralSmooth sectoralKernel_eq_amplitude
  mixedConstantChartCurvature from
  Coelestis.Microstructure.MullinsSekerkaMixedDegreeFlow
open private sectoralEquatorJet from Coelestis.Microstructure.MullinsSekerkaExteriorThreshold

private theorem baseGradient_hasDerivAt (Δ Γ R : ℝ) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaRadialField Δ Γ R) (mullinsSekerkaBaseGradient Δ Γ R) R := by
  apply (mullinsSekerka_radialField_hasDerivAt Δ Γ R R hR.ne').congr_deriv
  unfold mullinsSekerkaBaseGradient
  field_simp [hR.ne']

private theorem amplitude_first_variation (m : ℕ) (Δ Γ R : ℝ) (hm : 0 < m) (hR : 0 < R) :
    HasDerivAt (mixedAmplitude m Δ Γ R)
      (Γ * ((m : ℝ) * ((m : ℝ) + 3) / R ^ 2) - mullinsSekerkaBaseGradient Δ Γ R) 0 := by
  let Y := mullinsSekerkaSectoral m
  let κ := fun e => mullinsSekerkaRadialChartCurvature (fun x y => R + e * Y x y)
  have hUnit : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  have hSmooth := mixedSectoralSmooth m
  have hX : ContDiffAt ℝ 2 (fun x => Y x 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry Y ∘ fun x : ℝ => (x, (0 : ℝ))) 0
    exact hSmooth.comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 (by fun_prop)
  have hκ : HasDerivAt κ ((m : ℝ) * ((m : ℝ) + 3) / R ^ 2) 0 := by
    apply (mullinsSekerka_radial_chart_curvature_deriv R Y hR hSmooth).congr_deriv
    have hTrace := sectoralEquatorJet m hm hX
    change iteratedDeriv 2 (fun x => Y x 0) 0 + iteratedDeriv 2 (Y 0) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * Y 0 0 at hTrace
    rw [add_assoc, hTrace, hUnit]
    ring
  have hRadius : HasDerivAt (fun e : ℝ => R + e) 1 0 := (hasDerivAt_id' 0).const_add R
  have hBase := (baseGradient_hasDerivAt Δ Γ R hR).comp_of_eq 0 hRadius (by simp)
  change HasDerivAt (fun e => Γ * κ e - mullinsSekerkaRadialField Δ Γ R (R + e)) _ 0
  simpa only [Function.comp_apply, mul_one] using (hκ.const_mul Γ).fun_sub hBase

set_option maxHeartbeats 1000000 in

/-- The actual finite joint field matches the Gibbs–Thomson condition to
first order at every frame centre. -/
theorem mullinsSekerka_mixed_gibbsThomson_first_variation {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3)
    (hm : ∀ i ∈ modes, 0 < m i) (hP : ∀ i ∈ modes, P i ∈ harmonicHomogeneousSubmodule (m i + 1))
    (hR : 0 < R) :
    let residual := mullinsSekerkaMixedGibbsThomsonResidual modes m Δ Γ R Q P
    residual 0 = 0 ∧ HasDerivAt residual 0 0 := by
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  let height := fun x y => ∑ i ∈ modes, H i x y
  let c := fun i => H i 0 0
  let s := fun e : ℝ => R + e * height 0 0
  let κ := fun e => mullinsSekerkaRadialChartCurvature (fun x y => R + e * height x y)
  let base := mullinsSekerkaRadialField Δ Γ R
  let D := mullinsSekerkaBaseGradient Δ Γ R
  let K := fun i => (m i : ℝ) * ((m i : ℝ) + 3) / R ^ 2
  let field := fun e => base (s e) + ∑ i ∈ modes,
    mixedAmplitude (m i) Δ Γ R e * ((R + e) / s e) ^ (m i + 2) * c i
  have hChart (i : ι) (hi : i ∈ modes) :=
    mullinsSekerka_harmonic_frame_chart_trace (m i) Q (P i) (hP i hi)
  have hSmooth : ContDiffAt ℝ 2 (Function.uncurry height) (0, 0) := by
    change ContDiffAt ℝ 2 (fun z : ℝ × ℝ => ∑ i ∈ modes, H i z.1 z.2) (0, 0)
    simpa only [Function.uncurry, Finset.sum_apply, H] using
      (ContDiffAt.sum (s := modes) fun i hi => (hChart i hi).1)
  have hX (i : ι) (hi : i ∈ modes) : ContDiffAt ℝ 2 (fun x => H i x 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry (H i) ∘ fun x : ℝ => (x, (0 : ℝ))) 0
    exact (hChart i hi).1.comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 (by fun_prop)
  have hY (i : ι) (hi : i ∈ modes) : ContDiffAt ℝ 2 (H i 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry (H i) ∘ fun y : ℝ => ((0 : ℝ), y)) 0
    exact (hChart i hi).1.comp (f := fun y : ℝ => ((0 : ℝ), y)) 0 (by fun_prop)
  have hNumerator :
      2 * height 0 0 + iteratedDeriv 2 (fun x => height x 0) 0 + iteratedDeriv 2 (height 0) 0 =
        ∑ i ∈ modes, (2 * c i + (iteratedDeriv 2 (fun x => H i x 0) 0 +
          iteratedDeriv 2 (H i 0) 0)) := by
    dsimp only [height]
    rw [iteratedDeriv_fun_sum hX, iteratedDeriv_fun_sum hY, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact add_assoc _ _ _
  have hκ : HasDerivAt κ (∑ i ∈ modes, K i * c i) 0 := by
    apply (mullinsSekerka_radial_chart_curvature_deriv R height hR hSmooth).congr_deriv
    rw [hNumerator, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hChart i hi).2]
    unfold K c
    ring
  have hs0 : s 0 = R := by simp [s]
  have hs : HasDerivAt s (height 0 0) 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const (height 0 0)).const_add R
  have hsNe : s 0 ≠ 0 := by simpa only [hs0] using hR.ne'
  have hBase := (baseGradient_hasDerivAt Δ Γ R hR).comp_of_eq 0 hs hs0.symm
  have hF (i : ι) (hi : i ∈ modes) :
      HasDerivAt (fun e => mixedAmplitude (m i) Δ Γ R e * ((R + e) / s e) ^ (m i + 2) * c i)
        ((Γ * K i - D) * c i) 0 := by
    let factor := fun e => ((R + e) / s e) ^ (m i + 2)
    have hFactor : DifferentiableAt ℝ factor 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add R).differentiableAt.div hs.differentiableAt hsNe).pow _)
    have hAmp := amplitude_first_variation (m i) Δ Γ R (hm i hi) hR
    have hAmp0 := (mixedAmplitude_jet (m i) Δ Γ R hR).1
    simpa [factor, hs0, hR.ne', hAmp0, K, D] using (hAmp.fun_mul hFactor.hasDerivAt).mul_const (c i)
  have hField : HasDerivAt field (Γ * ∑ i ∈ modes, K i * c i) 0 := by
    apply (show HasDerivAt field _ 0 from
      hBase.fun_add (HasDerivAt.fun_sum (u := modes) hF)).congr_deriv
    change D * (∑ i ∈ modes, c i) + ∑ i ∈ modes, (Γ * K i - D) * c i = _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hResidual :
      mullinsSekerkaMixedGibbsThomsonResidual modes m Δ Γ R Q P = fun e => field e - Γ * κ e := by
    funext e
    unfold mullinsSekerkaMixedGibbsThomsonResidual field
    simp only [H, height, c, s, κ, base, sectoralKernel_eq_amplitude, add_sub_cancel_left]
  change mullinsSekerkaMixedGibbsThomsonResidual modes m Δ Γ R Q P 0 = 0 ∧
    HasDerivAt (mullinsSekerkaMixedGibbsThomsonResidual modes m Δ Γ R Q P) 0 0
  rw [hResidual]
  constructor
  · have hBase0 : base R = 2 * Γ / R := by
      unfold base mullinsSekerkaRadialField
      field_simp [hR.ne']
      ring
    have hA0 (i : ι) : mixedAmplitude (m i) Δ Γ R 0 = 0 :=
      (mixedAmplitude_jet (m i) Δ Γ R hR).1
    dsimp only [field, κ]
    simp [hs0, hBase0, hA0, mixedConstantChartCurvature R hR]
    ring
  · simpa only [sub_self] using hField.fun_sub (hκ.const_mul Γ)

end Coelestis.Microstructure
