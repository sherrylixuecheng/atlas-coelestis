import Mathlib

/-!
# QF-20 · Recovering the shell decomposition on the forward cone

Use a positive spectral measure in energy and three-momentum coordinates.
The invariant mass squared is recovered without choosing a mass measure.
For a reduced measure (shell normalization removed), assume a fixed
spatial profile on every invariant-mass window. A reference momentum
window of unit profile then determines the unique mass measure including
any atoms. The profile property is an input, not deduced here from
Lorentz invariance of Wightman distributions.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

noncomputable def klMassCoordinates (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) :=
  (z.1 ^ 2 - ∑ j, z.2 j ^ 2, z.2)

noncomputable def klEnergyCoordinates (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) :=
  (Real.sqrt (z.1 + ∑ j, z.2 j ^ 2), z.2)

/-- The sign of energy is essential to the inverse. -/
theorem kl_positive_inverse (z : ℝ × (Fin 3 → ℝ)) (hz : 0 ≤ z.1) :
    klEnergyCoordinates (klMassCoordinates z) = z := by
  simp [klEnergyCoordinates, klMassCoordinates, Real.sqrt_sq hz]

/-- Identification and uniqueness from rectangular spectral tests. -/
theorem kl_recover_shell_measure
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T) :
    ∃! ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates := by
  let joint := μ.map klMassCoordinates
  let ρ := (joint.restrict (univ ×ˢ W)).map Prod.fst
  haveI : IsFiniteMeasure (joint.restrict (univ ×ˢ W)) := hfin
  haveI : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hw (S : Set ℝ) (hs : MeasurableSet S) : ρ S = joint (S ×ˢ W) := by
    unfold ρ
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    rw [show Prod.fst ⁻¹' S ∩ (univ ×ˢ W) = S ×ˢ W by ext z; simp]
  have hp : ρ.prod ν = joint := by
    apply Measure.prod_eq
    intro S T hs ht
    rw [hw S hs]
    exact hprofile S T hs ht
  refine ⟨ρ, ⟨hp.symm, ?_⟩, ?_⟩
  · rw [hp]
    unfold joint
    rw [Measure.map_map (by unfold klEnergyCoordinates; fun_prop)
      (by unfold klMassCoordinates; fun_prop)]
    calc
      μ = μ.map id := Measure.map_id.symm
      _ = _ := Measure.map_congr (by
        filter_upwards [hpos] with z hz
        exact (kl_positive_inverse z hz).symm)
  · intro σ hσ
    ext S hs
    rw [hw S hs]
    change σ S = μ.map klMassCoordinates (S ×ˢ W)
    rw [hσ.1, Measure.prod_prod, hn, mul_one]

/-- Forward-cone support excludes negative mass squared. Nonnegative
energy alone, used for the inverse coordinate map, would not suffice. -/
theorem kl_no_spacelike_weight
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (ρ : Measure ℝ) (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hj : μ.map klMassCoordinates = ρ.prod ν)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ρ (Iio 0) = 0 := by
  have hm : Measurable klMassCoordinates := by unfold klMassCoordinates; fun_prop
  rw [← mul_one (ρ (Iio 0)), ← hn, ← Measure.prod_prod, ← hj,
    Measure.map_apply hm (measurableSet_Iio.prod hW)]
  refine measure_mono_null ?_ (ae_iff.mp hcone)
  intro z hz
  change klMassCoordinates z ∈ Iio 0 ×ˢ W at hz
  have hs : z.1 ^ 2 - (∑ j, z.2 j ^ 2) < 0 := hz.1
  exact not_le.mpr (sub_neg.mp hs)

/-! A direct mass-spectrum readout from the recovered positive measure.

This is the scalar spectral step used in the Källén--Lehmann route: once an
explicit positive product factorization is supplied and the momentum factor
is normalized as a probability measure, every integrable function of the
invariant mass is represented by its one-dimensional mass spectrum.  The
factorization is an assumption and is not derived from field axioms here.
-/
theorem kl_two_point_mass_representation
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ρ : Measure ℝ)
    (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ρ] [SigmaFinite ν]
    [IsProbabilityMeasure ν]
    (hfactor : μ.map klMassCoordinates = ρ.prod ν)
    (g : ℝ → ℂ) (hg : Integrable g ρ) :
    (∫ z, g (klMassCoordinates z).1 ∂μ) = ∫ m, g m ∂ρ := by
  have hprodint : Integrable (fun z : ℝ × (Fin 3 → ℝ) => g z.1) (ρ.prod ν) :=
    hg.comp_fst ν
  have hmap : Measurable klMassCoordinates := by
    unfold klMassCoordinates
    fun_prop
  have hfm : AEStronglyMeasurable (fun y : ℝ × (Fin 3 → ℝ) => g y.1)
      (Measure.map klMassCoordinates μ) := by
    rw [hfactor]
    exact hprodint.aestronglyMeasurable
  change (∫ z, (fun y : ℝ × (Fin 3 → ℝ) => g y.1) (klMassCoordinates z) ∂μ) = _
  calc
    _ = ∫ y, (fun y : ℝ × (Fin 3 → ℝ) => g y.1) y ∂(Measure.map klMassCoordinates μ) := by
      symm
      exact integral_map hmap.aemeasurable hfm
    _ = ∫ y, (fun y : ℝ × (Fin 3 → ℝ) => g y.1) y ∂(ρ.prod ν) := by rw [hfactor]
    _ = ∫ m, g m ∂ρ := by
      change (∫ y, g y.1 ∂(ρ.prod ν)) = _
      rw [integral_prod (fun y : ℝ × (Fin 3 → ℝ) => g y.1) hprodint]
      simp

end Coelestis.QuantumFieldTheory
