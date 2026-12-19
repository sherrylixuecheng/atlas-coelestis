import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion

/-!
# The velocity analysis map, and the second order of the velocity inversion

`Limit/EpsilonLimit/PhysicalPDE/Inversion.lean` lands one half of the velocity-space Fourier
inversion in this repository's convention:

    ∫_{ℝ^d} (𝒮 g)(v) · e^{−i⟪ξ,v⟫} dv = g(ξ) ,      (𝒮 g)(v) = (2π)^{−d}∫ g(η)e^{i⟪η,v⟫}dη

(`Limit.integral_velocitySynthesis_mul_conjMode`).  The *analysis-direction* transfer of a physical
competitor needs the **other** half — the synthesis inverts the analysis, `𝒮(𝒜 g) = g` — because
the map that reads a coefficient field off a physical function applies `𝒜` in the velocity and
`Limit.profileReconstruction` applies `𝒮`.

## Why this is not a second appeal to Mathlib's inversion theorem

The two orders differ by the **reflection** `ξ ↦ −ξ` and nothing else: in this repository's
`2π`-free convention

    (𝒜 g)(ξ) = (2π)^d · (𝒮 g)(−ξ)                    (`velocityAnalysis_eq`)

as an identity of Bochner integrals, valid at the junk value too, because the two characters
`e^{−i⟪ξ,v⟫}` and `e^{i⟪v,ξ⟫}` are the same function of `v` up to the sign of the frequency and the
real inner product is symmetric.  So `𝒮(𝒜 g) = g` follows from `𝒜(𝒮 g) = g` by one
change of variables `η ↦ −η`, which is measure preserving for Lebesgue measure on a normed space
(`MeasureTheory.integral_neg_eq_self`).  **No new Fourier-inversion hypothesis appears**: the
hypothesis list is literally the landed one, because `Integrable (𝒜 g)` and `Integrable (𝒮 g)`
are equivalent through the same reflection.

## Interval and regime

Every `d`; `g` continuous and integrable with integrable synthesis.  No horizon, no time, no
Landau-damping object: this module is generic harmonic analysis and travels with
`LandauDamping/Physical/` as a promotion candidate.

## Main declarations

* `Limit.velocityAnalysis`
* `Limit.velocityAnalysis_eq`
* `Limit.velocitySynthesis_velocityAnalysis`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The analysis map -/

/-- **The velocity analysis map** `(𝒜 g)(ξ) = ∫_{ℝ^d} g(v) e^{−i⟪ξ,v⟫} dv`, the *unnormalized*
forward transform of this repository's `2π`-free velocity convention — exactly the integrand of
`Limit.integral_velocitySynthesis_mul_conjMode`, given a name so that the two orders of the
inversion can be stated as composites rather than as unfolded integrals.

Regime: every `d`, `g`, `ξ`.  A Bochner integral, hence junk (`0`) where `g` is not integrable. -/
def velocityAnalysis (g : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin d), g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))

theorem velocityAnalysis_def (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis g xi
      = ∫ v : EuclideanSpace ℝ (Fin d), g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) :=
  rfl

/-- The velocity character at a negated frequency is the conjugate character, as a pointwise
identity of the two integrands.  Unconditional. -/
theorem velocityMode_neg_eq (eta v : EuclideanSpace ℝ (Fin d)) :
    velocityMode (-eta) v = Complex.exp (-(Complex.I * ((⟪v, eta⟫ : ℝ) : ℂ))) := by
  rw [velocityMode_def]
  congr 1
  rw [inner_neg_left, real_inner_comm]
  push_cast
  ring

/-- **The reflection identity.**  `(𝒜 g)(ξ) = (2π)^d · (𝒮 g)(−ξ)`.

Unconditional: the two integrands are the same function of the integration variable, the real
inner product being symmetric, so this holds at the Bochner integral's junk value too. -/
theorem velocityAnalysis_eq (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis g xi
      = ((velocitySynthesisNormalization d : ℂ))⁻¹ * velocitySynthesis g (-xi) := by
  have hne : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < velocitySynthesisNormalization d := velocitySynthesisNormalization_pos d
    exact_mod_cast hpos.ne'
  rw [velocitySynthesis_def, velocityAnalysis_def]
  have hcongr : (∫ eta : EuclideanSpace ℝ (Fin d), g eta * velocityMode eta (-xi))
      = ∫ v : EuclideanSpace ℝ (Fin d),
          g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    congr 1
    rw [velocityMode_def]
    congr 1
    rw [inner_neg_right, real_inner_comm]
    push_cast
    ring
  rw [hcongr]
  field_simp

/-- The analysis map is integrable exactly when the synthesis is — they differ by a reflection and
a nonzero constant. -/
theorem integrable_velocityAnalysis_iff (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    Integrable (velocityAnalysis g) volume ↔ Integrable (velocitySynthesis g) volume := by
  have hne : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < velocitySynthesisNormalization d := velocitySynthesisNormalization_pos d
    exact_mod_cast hpos.ne'
  have hfun : velocityAnalysis g
      = fun xi : EuclideanSpace ℝ (Fin d) =>
          ((velocitySynthesisNormalization d : ℂ))⁻¹ * velocitySynthesis g (-xi) :=
    funext fun xi => velocityAnalysis_eq g xi
  constructor
  · intro h
    rw [hfun] at h
    have h' : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        velocitySynthesis g (-xi)) volume := by
      simpa [hne] using h.const_mul ((velocitySynthesisNormalization d : ℂ))
    simpa using h'.comp_neg
  · intro h
    rw [hfun]
    exact ((h.comp_neg)).const_mul _

/-! ## The landed order, renamed -/

/-- **The landed inversion, in the analysis-map spelling**: `𝒜(𝒮 g) = g`. -/
theorem velocityAnalysis_velocitySynthesis {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : Continuous g) (hint : Integrable g volume)
    (hsyn : Integrable (velocitySynthesis g) volume) (xi : EuclideanSpace ℝ (Fin d)) :
    velocityAnalysis (velocitySynthesis g) xi = g xi :=
  integral_velocitySynthesis_mul_conjMode hcont hint hsyn xi

/-! ## The second order -/

/-- **The synthesis inverts the analysis**: `𝒮(𝒜 g) = g`.

The hypotheses are the landed ones verbatim — `g` continuous and integrable with integrable
synthesis — because `Integrable (𝒜 g)` is the same condition
(`integrable_velocityAnalysis_iff`).  This is the order the *analysis* direction of the physical
competitor needs: the coefficient field is read off `g` by `𝒜`, and
`Limit.profileReconstruction` puts it back by `𝒮`. -/
theorem velocitySynthesis_velocityAnalysis {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : Continuous g) (hint : Integrable g volume)
    (hsyn : Integrable (velocitySynthesis g) volume) (v : EuclideanSpace ℝ (Fin d)) :
    velocitySynthesis (velocityAnalysis g) v = g v := by
  have hne : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < velocitySynthesisNormalization d := velocitySynthesisNormalization_pos d
    exact_mod_cast hpos.ne'
  -- unfold the outer synthesis and replace the analysis by its reflection
  have hstep1 : (∫ eta : EuclideanSpace ℝ (Fin d), velocityAnalysis g eta * velocityMode eta v)
      = ((velocitySynthesisNormalization d : ℂ))⁻¹ *
          ∫ eta : EuclideanSpace ℝ (Fin d), velocitySynthesis g (-eta) * velocityMode eta v := by
    have h1 : (∫ eta : EuclideanSpace ℝ (Fin d), velocityAnalysis g eta * velocityMode eta v)
        = ∫ eta : EuclideanSpace ℝ (Fin d),
            ((velocitySynthesisNormalization d : ℂ))⁻¹ *
              (velocitySynthesis g (-eta) * velocityMode eta v) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
      dsimp only
      rw [velocityAnalysis_eq g eta]
      ring
    rw [h1]
    exact integral_const_mul _ _
  -- the reflection `eta ↦ -eta` is measure preserving
  have hstep2 : (∫ eta : EuclideanSpace ℝ (Fin d), velocitySynthesis g (-eta) * velocityMode eta v)
      = ∫ eta : EuclideanSpace ℝ (Fin d),
          velocitySynthesis g eta * Complex.exp (-(Complex.I * ((⟪v, eta⟫ : ℝ) : ℂ))) := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun eta : EuclideanSpace ℝ (Fin d) =>
        velocitySynthesis g eta * Complex.exp (-(Complex.I * ((⟪v, eta⟫ : ℝ) : ℂ))))
    rw [← hneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
    dsimp only
    congr 1
    rw [velocityMode_def]
    congr 1
    rw [inner_neg_right, real_inner_comm]
    push_cast
    ring
  rw [velocitySynthesis_def, hstep1, hstep2, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]
  exact velocityAnalysis_velocitySynthesis hcont hint hsyn v

end

end Limit

end LandauDamping
