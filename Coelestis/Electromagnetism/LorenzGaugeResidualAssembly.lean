import Coelestis.Electromagnetism.LorenzWaveEquationReduction

/-!
# EL-07 · Smooth Lorenz gauge residuals and retarded uniqueness

On Minkowski spacetime in units with light speed one, the Lorenz condition for
the gauge-transformed potential is equivalent to the scalar wave equation
`□χ = -∂_μ A^μ`. Once one smooth correction is chosen, all smooth
corrections are obtained from it by adding a solution of the homogeneous
wave equation. For a smooth potential with past-compact divergence, the
retarded correction has causal future support, preserves the field-strength
tensor, and is unique among smooth past-compact corrections.

The proof expands the divergence using the diagonal Minkowski metric and
uses the localized scalar wave uniqueness theorem for the final support
class. The gauge condition is named for L. Lorenz, *On the identity of the
vibrations of light with electrical currents*, Phil. Mag. 34 (1867), 287–301,
doi:10.1080/14786446708639882.

Catalogue id: EL-07.
-/

set_option autoImplicit false

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

private theorem lorenz_divergence_gauge_transform {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (χ : smoothFields d ℝ) (x : SpaceTime d) :
    (∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x) =
      (∑ μ, ∂_ μ (fun y => A y μ) x) + (smoothWaveOperator χ : SpaceTime d → ℝ) x := by
  have hAcomp (μ : Fin 1 ⊕ Fin d) : Differentiable ℝ (fun y => A y μ) :=
    ((Lorentz.Vector.coordCLM μ).contDiff.comp hA).differentiable (by simp)
  have hχ : ContDiff ℝ ∞ (χ : SpaceTime d → ℝ) := smoothFields_contDiff χ
  have hDeriv (μ : Fin 1 ⊕ Fin d) :
      Differentiable ℝ (∂_ μ (χ : SpaceTime d → ℝ)) :=
    SpaceTime.differentiable_deriv μ _ (hχ.of_le (by simp))
  have hTerm (μ : Fin 1 ⊕ Fin d) :
      ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x =
        ∂_ μ (fun y => A y μ) x + (η μ μ : ℝ) * ∂_ μ (∂_ μ (χ : SpaceTime d → ℝ)) x := by
    have hComp : (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) =
        (fun y => A y μ) + (η μ μ : ℝ) • ∂_ μ (χ : SpaceTime d → ℝ) := by
      funext y
      simp [gaugeTransform_apply, ofGradient_apply]
    rw [hComp, SpaceTime.deriv_add _ _ _ (hAcomp μ) ((hDeriv μ).const_smul _),
      SpaceTime.deriv_const_smul _ _ (hDeriv μ)]
    rfl
  simp only [hTerm, Finset.sum_add_distrib, smoothWaveOperator_coe, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- The Lorenz condition on a smoothly transformed potential holds exactly
when the gauge function solves the scalar sourced wave equation. -/
theorem lorenz_gauge_transform_iff_wave_eq {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (χ : smoothFields d ℝ) :
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x = 0) ↔
      ∀ x, (smoothWaveOperator χ : SpaceTime d → ℝ) x =
        -∑ μ, ∂_ μ (fun y => A y μ) x := by
  constructor
  · intro h x
    have hx := h x
    rw [lorenz_divergence_gauge_transform A hA χ x] at hx
    linarith
  · intro h x
    rw [lorenz_divergence_gauge_transform A hA χ x, h x, add_neg_cancel]

/-- With a fixed smooth Lorenz-gauge correction, adding a smooth residual
preserves the gauge condition exactly when its wave operator vanishes. -/
theorem lorenz_gauge_residual_iff_homogeneous {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (χ ρ : smoothFields d ℝ)
    (hχ : ∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x = 0) :
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform
      ((χ + ρ : smoothFields d ℝ) : SpaceTime d → ℝ) A y μ) x = 0) ↔
      smoothWaveOperator ρ = 0 := by
  have hSource := (lorenz_gauge_transform_iff_wave_eq A hA χ).mp hχ
  rw [lorenz_gauge_transform_iff_wave_eq A hA (χ + ρ)]
  constructor
  · intro h
    apply Subtype.ext
    funext x
    have hx := h x
    rw [map_add] at hx
    change (smoothWaveOperator χ : SpaceTime d → ℝ) x +
      (smoothWaveOperator ρ : SpaceTime d → ℝ) x =
        -∑ μ, ∂_ μ (fun y => A y μ) x at hx
    change (smoothWaveOperator ρ : SpaceTime d → ℝ) x = 0
    linarith [hSource x]
  · intro h x
    rw [map_add, h, add_zero]
    exact hSource x

/-- For past-compact divergence there is a unique smooth past-compact
Lorenz-gauge correction. Its support satisfies the retarded causal bound
and the correction preserves the field strength. -/
theorem lorenz_gauge_retarded_unique {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A)
    (hDiv : (causalRelation d).IsPastCompact (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x))) :
    ∃ χ : smoothFields d ℝ,
      (causalRelation d).IsPastCompact (tsupport (χ : SpaceTime d → ℝ)) ∧
      tsupport (χ : SpaceTime d → ℝ) ⊆ (causalRelation d).causalFuture
        (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (χ : SpaceTime d → ℝ) A y μ) x = 0) ∧
      (∀ x, (gaugeTransform (χ : SpaceTime d → ℝ) A).toFieldStrength x =
        A.toFieldStrength x) ∧
      ∀ ψ : smoothFields d ℝ,
        (causalRelation d).IsPastCompact (tsupport (ψ : SpaceTime d → ℝ)) →
        (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform (ψ : SpaceTime d → ℝ) A y μ) x = 0) →
        ψ = χ := by
  obtain ⟨χ, hχ, hSupport, hLorenz, hField⟩ := lorenz_gauge_exists_of_pastCompact A hA hDiv
  let u : smoothFields d ℝ := ⟨χ, hχ⟩
  have hPast : (causalRelation d).IsPastCompact (tsupport (u : SpaceTime d → ℝ)) :=
    CausalRelation.IsPastCompact.mono (causalRelation d)
      (CausalRelation.IsPastCompact.causalFuture (causalRelation d)
        (hasCompactCausalDiamonds d) hDiv) (isClosed_tsupport _) hSupport
  refine ⟨u, hPast, hSupport, hLorenz, hField, ?_⟩
  intro ψ hψPast hψLorenz
  let P := equation (d := d) (V := ℝ) 0
  have hψWave := (lorenz_gauge_transform_iff_wave_eq A hA ψ).mp hψLorenz
  have huWave := (lorenz_gauge_transform_iff_wave_eq A hA u).mp hLorenz
  have hSame : smoothWaveOperator ψ = smoothWaveOperator u := by
    apply Subtype.ext
    funext x
    exact (hψWave x).trans (huWave x).symm
  refine (Minkowski.smoothPastLocalization P).pastCompact_unique
    (realRetardedGreenOperator (d := d) 0) hψPast hPast ?_
  change KleinGordon.Spacetime.operator 0 ψ = KleinGordon.Spacetime.operator 0 u
  simpa [KleinGordon.Spacetime.operator] using hSame

end Coelestis.Electromagnetism
