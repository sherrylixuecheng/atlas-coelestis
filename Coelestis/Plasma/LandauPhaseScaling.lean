import Coelestis.Plasma.VlasovPhaseSpaceConservation

import LandauDamping.Book.Independent.PhysicalCompetitor
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TorusBox
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unit-cell and physical torus phase-space coordinates (PL-16)

Scaling both position and velocity by `2π` preserves the form of the free
transport term in the Vlasov equation. The pushforward of the unit-cell phase
measure is the physical measure times the inverse position and velocity
Jacobian. The velocity carrier is changed to EuclideanSpace by its canonical
volume-preserving equivalence.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory LandauDamping.IndepMV
open CylinderFourier.Internal.TorusBox
open scoped ENNReal

/-- Convert the unit-period phase coordinates to the `2π`-periodic source
coordinates, scaling velocity by the same factor. -/
noncomputable def landauPhysicalPhase {d : ℕ} (p : VlasovPhaseSpace d) :
    (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) :=
  ((2 * Real.pi) • p.1, WithLp.toLp 2 ((2 * Real.pi) • p.2))

/-- The position and velocity dilations each have Jacobian factor `(2π)^{-d}`
when applied to the position cell and to velocity Lebesgue measure. -/
theorem landauPhysicalPhase_map_marginals (d : ℕ) :
    Measure.map (fun x : Fin d → ℝ => (2 * Real.pi) • x)
      (volume.restrict (vlasovCell d)) =
      ENNReal.ofReal (((2 * Real.pi) ^ d : ℝ)⁻¹) • boxMeasure d ∧
    Measure.map (fun v : Fin d → ℝ => WithLp.toLp 2 ((2 * Real.pi) • v)) volume =
      ENNReal.ofReal (((2 * Real.pi) ^ d : ℝ)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let r : ℝ := 2 * Real.pi
  let X := Fin d → ℝ
  let xScale : X → X := fun x => r • x
  let vScale : X → EuclideanSpace ℝ (Fin d) := (WithLp.toLp 2) ∘ xScale
  let J : ℝ≥0∞ := ENNReal.ofReal ((r ^ d)⁻¹)
  have hr : 0 < r := Real.two_pi_pos
  have hm : Measurable xScale :=
    ((continuous_const : Continuous fun _ : X => r).smul continuous_id).measurable
  have hv : Measurable vScale :=
    (PiLp.volume_preserving_toLp (Fin d)).measurable.comp hm
  let scaleLin : X →ₗ[ℝ] X := r • LinearMap.id
  have hdet : LinearMap.det scaleLin = r ^ d := by
    simp [scaleLin, LinearMap.det_smul, X]
  have hxVol : Measure.map xScale volume = J • (volume : Measure X) := by
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := scaleLin)
      (by rw [hdet]; exact (pow_pos hr _).ne')
    rw [hdet, abs_of_pos (inv_pos.mpr (pow_pos hr _))] at h
    exact h
  have hPre : xScale ⁻¹' PeriodicBoxIntegral.periodicBox d = vlasovCell d := by
    ext x
    constructor
    · intro hx
      refine Set.mem_pi.mpr fun i _ => ?_
      have hi := Set.mem_pi.mp hx i (Set.mem_univ _)
      change 0 ≤ r * x i ∧ r * x i ≤ r at hi
      exact ⟨nonneg_of_mul_nonneg_right hi.1 hr,
        (mul_le_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using hi.2)⟩
    · intro hx
      refine Set.mem_pi.mpr fun i _ => ?_
      have hi : x i ∈ Set.Icc (0 : ℝ) 1 := Set.mem_pi.mp hx i (Set.mem_univ _)
      change 0 ≤ r * x i ∧ r * x i ≤ r
      exact ⟨mul_nonneg hr.le hi.1, by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hi.2 hr.le⟩
  have hPos : Measure.map xScale ((volume : Measure X).restrict (vlasovCell d)) =
      J • boxMeasure d := by
    rw [← hPre, ← Measure.restrict_map hm, hxVol, Measure.restrict_smul,
      boxMeasure_eq_volume_restrict_periodicBox]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hVel : Measure.map vScale (volume : Measure X) =
      J • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [show vScale = WithLp.toLp 2 ∘ xScale from rfl,
      ← Measure.map_map (PiLp.volume_preserving_toLp (Fin d)).measurable hm,
      hxVol, Measure.map_smul, (PiLp.volume_preserving_toLp (Fin d)).map_eq]
    exact (PiLp.volume_preserving_toLp (Fin d)).measurable.aemeasurable
  exact ⟨hPos, hVel⟩

/-- The unit phase-space pushforward combines both Jacobian factors. -/
theorem landauPhysicalPhase_map_measure (d : ℕ) :
    Measure.map (landauPhysicalPhase (d := d)) (vlasovTorusMeasure d) =
      (ENNReal.ofReal (((2 * Real.pi) ^ d : ℝ)⁻¹)) ^ 2 • physicalMeasure d := by
  let X := Fin d → ℝ
  let s : X → X := fun x => (2 * Real.pi) • x
  let v : X → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 (s x)
  have hs : Continuous s :=
    ((continuous_const : Continuous fun _ : X => 2 * Real.pi).smul continuous_id)
  have hToLp : Continuous (WithLp.toLp 2 : X → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  have hv : Continuous v := hToLp.comp hs
  change Measure.map (Prod.map s v) ((volume.restrict (vlasovCell d)).prod volume) = _
  obtain ⟨hPos, hVel⟩ := landauPhysicalPhase_map_marginals d
  change Measure.map s _ = _ at hPos
  change Measure.map v _ = _ at hVel
  rw [← Measure.map_prod_map _ _ hs.measurable hv.measurable, hPos, hVel,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]
  rfl

/-- The real distribution in unit-position coordinates. -/
noncomputable def landauUnitDensity {d : ℕ}
    (u : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (z : VlasovPhaseSpace d) : ℝ :=
  (u t (landauPhysicalPhase z).1 (landauPhysicalPhase z).2).re

/-- The force in the same unit-position coordinates. -/
noncomputable def landauUnitField {d : ℕ}
    (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ)
    (t : ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  (∑' k : Fin d → ℤ, Ehat t k j * posChar k ((2 * Real.pi) • x)).re / (2 * Real.pi)

/-- The physical Vlasov equation becomes the usual real Vlasov equation after
the equal position and velocity dilations. The force is divided by the dilation. -/
theorem landauUnitDensity_pde {d : ℕ} {W : (Fin d → ℤ) → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ}
    {u : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat : ℝ → (Fin d → ℤ) → ℂ}
    {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (H : IsPhysicalCompetitor W T K L n0 u rhoHat Ehat)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (z : VlasovPhaseSpace d) :
    fderiv ℝ (Function.uncurry (landauUnitDensity u)) (t, z)
      (1, (z.2, landauUnitField Ehat t z.1)) = 0 := by
  classical
  obtain ⟨_, _, hReal, _, _, _, _, _, _, _, _, hPde⟩ := H
  let r : ℝ := 2 * Real.pi
  have hr : r ≠ 0 := Real.two_pi_pos.ne'
  let X := Fin d → ℝ
  let V := EuclideanSpace ℝ (Fin d)
  let velocityCLM : X →L[ℝ] V :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let S : VlasovPhaseSpace d →L[ℝ] X × V :=
    (r • ContinuousLinearMap.fst ℝ X X).prod
      (velocityCLM.comp (r • ContinuousLinearMap.snd ℝ X X))
  let St : (ℝ × VlasovPhaseSpace d) →L[ℝ] ℝ × X × V :=
    (ContinuousLinearMap.fst ℝ ℝ (VlasovPhaseSpace d)).prod
      (S.comp (ContinuousLinearMap.snd ℝ ℝ (VlasovPhaseSpace d)))
  let x : X := r • z.1
  let v : V := velocityCLM (r • z.2)
  let G : ℝ × X × V → ℂ := fun p => u p.1 p.2.1 p.2.2
  obtain ⟨D, hDiff, hEq⟩ := hPde t ht x v
  change HasFDerivAt G D (St (t, z)) at hDiff
  have hRealG (p : ℝ × X × V) : (G p).im = 0 := by
    have hz := congrArg Complex.im (hReal p.1 p.2.1 p.2.2)
    change (star (G p)).im = (G p).im at hz
    rw [Complex.star_def, Complex.conj_im] at hz
    linarith
  have hImag : Complex.imCLM.comp D = 0 := by
    have hD := Complex.imCLM.hasFDerivAt.comp (St (t, z)) hDiff
    have hG : Complex.imCLM ∘ G = fun _ => (0 : ℝ) :=
      funext hRealG
    rw [hG] at hD
    exact hD.unique (hasFDerivAt_const 0 _)
  have hImagD (p : ℝ × X × V) : (D p).im = 0 := by
    exact congrArg (fun (L : (ℝ × X × V) →L[ℝ] ℝ) => L p) hImag
  have hRealD := Complex.reCLM.hasFDerivAt.comp (t, z) (hDiff.comp (t, z) St.hasFDerivAt)
  have hFun : Function.uncurry (landauUnitDensity u) = Complex.reCLM ∘ G ∘ St := rfl
  rw [hFun, hRealD.fderiv]
  let E (j : Fin d) : ℂ := ∑' k : Fin d → ℤ, Ehat t k j * posChar k x
  let base : ℝ × X × V := (1, (fun i => v i), 0)
  let basis (i : Fin d) : ℝ × X × V := (0, 0, EuclideanSpace.single i 1)
  have hForce : r • landauUnitField Ehat t z.1 = fun i => (E i).re := by
    funext i
    change r * ((E i).re / r) = (E i).re
    field_simp
  have hBasis : velocityCLM (fun i => (E i).re) =
      ∑ i : Fin d, (E i).re • EuclideanSpace.single i 1 := by
    have hExpand : (fun i => (E i).re) =
        ∑ i : Fin d, (E i).re • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    calc
      _ = velocityCLM (∑ i : Fin d, (E i).re • Pi.single i (1 : ℝ)) := congrArg velocityCLM hExpand
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        rfl
  have hvPos : r • z.2 = fun i => v i := rfl
  have hSplit : St (1, (z.2, landauUnitField Ehat t z.1)) =
      base + ∑ i : Fin d, (E i).re • basis i := by
    change (1, r • z.2, velocityCLM (r • landauUnitField Ehat t z.1)) = _
    rw [hForce, hBasis, hvPos]
    have hSum : (∑ i : Fin d, (E i).re • basis i) =
        (0, 0, ∑ i : Fin d, (E i).re • EuclideanSpace.single i 1) := by
      let embed : V →L[ℝ] ℝ × X × V :=
        (ContinuousLinearMap.inr ℝ ℝ (X × V)).comp (ContinuousLinearMap.inr ℝ X V)
      calc
        _ = ∑ i : Fin d, embed ((E i).re • EuclideanSpace.single i 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          rfl
        _ = embed (∑ i : Fin d, (E i).re • EuclideanSpace.single i 1) :=
          (map_sum embed _ _).symm
        _ = _ := rfl
    rw [hSum]
    simp [base]
  change (D (St (1, (z.2, landauUnitField Ehat t z.1)))).re = 0
  rw [hSplit, map_add, map_sum, Complex.add_re, Complex.re_sum]
  have hTerms (i : Fin d) : (D ((E i).re • basis i)).re = (E i * D (basis i)).re := by
    rw [map_smul]
    simp [Complex.mul_re, hImagD]
  simp_rw [hTerms]
  have hEq' : D base + ∑ i : Fin d, E i * D (basis i) = 0 := hEq
  simpa only [Complex.add_re, Complex.re_sum, Complex.zero_re] using congrArg Complex.re hEq'

end Coelestis.Plasma
