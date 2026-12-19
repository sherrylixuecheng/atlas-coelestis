import LandauDamping.Physical.Multiplier
import LandauDamping.Limit.EquilibriumBridge.SchwartzDatum
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation

/-!
# The velocity dilation: reconstructing the **literal** physical equilibrium

## The problem this file closes

Two Fourier conventions meet at the equilibrium, and until this file they did not meet cleanly.

* This repository's own pair is `2π`-free:
  `Limit.velocityAnalysis g ξ = ∫ g(v)e^{−i⟪ξ,v⟫}dv` and
  `Limit.velocitySynthesis g v = (2π)^{−d}∫ g(η)e^{i⟪η,v⟫}dη`, proved mutually inverse by
  `Limit.velocitySynthesis_velocityAnalysis`.
* `Limit.analyticMomentFamilyOfSchwartz f0` builds the equilibrium's moment family out of
  **Mathlib's** transform `𝓕 g(ξ) = ∫ g(v)e^{−2πi⟪ξ,v⟫}dv`, through
  `Limit.schwartzProfile f0 = 𝓕 f⁰ ∘ chart`.

The consequence, recorded at `_formalization/deferrals.yaml` under
`MATH-R10-competitor-coefficient-convention`:
`Limit.EpsilonLimitEquationSetup.classicalSolution` reconstructs the equilibrium as
`velocitySynthesis (𝓕 f⁰)`, and **that is not `f⁰`** — substituting in the two displays gives
`velocitySynthesis (𝓕 f)(v) = (2π)^{−d}f(v/(2π))`, a dilated and rescaled proxy. So the public
initial-trace clause, read at a Schwartz `f⁰`, compares against the proxy rather than against the
source's own `f⁰`, and the uniqueness clause's competitor cannot be said to subtract the literal
equilibrium.

## The fix, and why it is local

The register's two candidate resolutions were (b) redefine the competitor to subtract the proxy —
which discloses a gap rather than closing one — and a repository-wide convention change under the
whole existence side. **Neither is needed.** The mismatch is a dilation of the *argument* of one
Schwartz function, and dilation is a bijection of `𝓢(ℝ^d)`. So it can be absorbed by feeding the
machinery a dilated equilibrium rather than by changing what the machinery does with it:

    Limit.velocityDilate f⁰ := (2π)^d · f⁰(2π·)    (a Schwartz map)

is built so that `𝓕 (velocityDilate f⁰) = velocityAnalysis f⁰` **on the nose**
(`Limit.fourier_velocityDilate_eq_velocityAnalysis`), after which the landed inversion applies and

    velocitySynthesis (𝓕 (velocityDilate f⁰)) = f⁰ .

Nothing in `Limit/EquilibriumBridge/` changes, `Limit.schwartzProfile` keeps its definition, and
every already-landed consumer of `Limit.analyticMomentFamilyOfSchwartz` — the five public assembly
files, `Limit/EpsilonLimit/HkmClass/`, the Gaussian witness — is untouched. This file is purely
additive.

## The deliverable

`Limit.equilibriumSummand_velocityDilate` is the equilibrium summand of the public initial-trace
clause, evaluated:

    (fourierModeNormalization d)⁻¹ ·
      profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f⁰) 0) 0 v = f⁰ v .

That is the lemma whose *absence* the register entry records ("a grep finds no lemma anywhere
reducing `profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) 0 v` to `f0 v` or any
multiple"). Its unconditional precursor
`Limit.profileReconstruction_analyticMomentFamilyOfSchwartz` evaluates the same reconstruction at
an *arbitrary* Schwartz `g`, and is where the `(2π)`-dilation of the register's computation becomes
visible in Lean rather than in prose.

## Interval and regime

No time variable, no `ε`, no radius, no smallness. Every dimension `d`, every Schwartz `f⁰`, every
mode index, every `v`. Global on `ℝ^d`.

## Faithfulness

`helper` — no labelled source statement. This is the convention audit that lets `cleanLD.tex`'s own
`f⁰` stand in the public clause.
-/

namespace LandauDamping

namespace Limit

open FieldTrace Geometry MeasureTheory PeriodicSynthesis SchwartzMap

open scoped FourierTransform RealInnerProductSpace

variable {d : ℕ}

/-! ## The dilation as a Schwartz map -/

/-- The dilation `v ↦ (2π)·v` has temperate growth: it is a continuous linear map. -/
theorem hasTemperateGrowth_twoPiSmul :
    Function.HasTemperateGrowth
      (fun v : EuclideanSpace ℝ (Fin d) => (2 * Real.pi : ℝ) • v) := by
  have h : (fun v : EuclideanSpace ℝ (Fin d) => (2 * Real.pi : ℝ) • v)
      = ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    funext v; simp
  rw [h]
  exact ContinuousLinearMap.hasTemperateGrowth
    ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))

/-- The growth lower bound `SchwartzMap.compCLM` asks of the dilation: `2π > 0`, so the map does
not crush the norm. -/
theorem upper_twoPiSmul :
    ∃ k C, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ≤ C * (1 + ‖(2 * Real.pi : ℝ) • x‖) ^ k := by
  refine ⟨1, (2 * Real.pi)⁻¹, fun x => ?_⟩
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi, pow_one, le_inv_mul_iff₀ hpi]
  nlinarith [norm_nonneg x, Real.pi_pos]

/-- **The velocity dilation** `(𝒟f⁰)(v) = (2π)^d·f⁰(2π v)`, as a Schwartz map.

The constant is exactly the Jacobian of the substitution, chosen so that the Mathlib transform of
`𝒟f⁰` is this repository's own `Limit.velocityAnalysis` of `f⁰` with **no** leftover factor. -/
noncomputable def velocityDilate (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  ((((2 * Real.pi) ^ d : ℝ)) : ℂ) •
    SchwartzMap.compCLM ℂ hasTemperateGrowth_twoPiSmul upper_twoPiSmul f0

theorem velocityDilate_apply (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    velocityDilate f0 v = ((((2 * Real.pi) ^ d : ℝ)) : ℂ) * f0 ((2 * Real.pi : ℝ) • v) := by
  rw [velocityDilate, SchwartzMap.smul_apply,
    SchwartzMap.compCLM_apply ℂ hasTemperateGrowth_twoPiSmul upper_twoPiSmul]
  simp [smul_eq_mul]

/-- The reciprocal dilation `v ↦ (2π)⁻¹·v` has temperate growth, for the same reason. -/
theorem hasTemperateGrowth_invTwoPiSmul :
    Function.HasTemperateGrowth
      (fun v : EuclideanSpace ℝ (Fin d) => (((2 * Real.pi)⁻¹ : ℝ)) • v) := by
  have h : (fun v : EuclideanSpace ℝ (Fin d) => (((2 * Real.pi)⁻¹ : ℝ)) • v)
      = ((((2 * Real.pi)⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    funext v; simp
  rw [h]
  exact ContinuousLinearMap.hasTemperateGrowth
    ((((2 * Real.pi)⁻¹ : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))

/-- The growth lower bound for the reciprocal dilation. -/
theorem upper_invTwoPiSmul :
    ∃ k C, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ≤ C * (1 + ‖(((2 * Real.pi)⁻¹ : ℝ)) • x‖) ^ k := by
  have hpi : (0:ℝ) < (2 * Real.pi)⁻¹ := by positivity
  refine ⟨1, ((2 * Real.pi)⁻¹)⁻¹, fun x => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi, pow_one, le_inv_mul_iff₀ hpi]
  nlinarith [norm_nonneg x, hpi]

/-- **The dilation is onto `𝓢(ℝ^d_v,ℂ)`**, with this explicit inverse `(2π)^{−d}·g((2π)⁻¹·)`.

This is what makes reading a public theorem at `velocityDilate f⁰` a *restatement* and not a
restriction: the equilibrium binder still ranges over every Schwartz function. -/
noncomputable def velocityDilateInv (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  (((((2 * Real.pi) ^ d : ℝ))⁻¹ : ℝ) : ℂ) •
    SchwartzMap.compCLM ℂ hasTemperateGrowth_invTwoPiSmul upper_invTwoPiSmul g

theorem velocityDilate_velocityDilateInv (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    velocityDilate (velocityDilateInv g) = g := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  have hne : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := by positivity
  ext v
  rw [velocityDilate_apply, velocityDilateInv, SchwartzMap.smul_apply,
    SchwartzMap.compCLM_apply ℂ hasTemperateGrowth_invTwoPiSmul upper_invTwoPiSmul]
  have hv : (((2 * Real.pi)⁻¹ : ℝ)) • ((2 * Real.pi : ℝ) • v) = v := by
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hpi), one_smul]
  simp only [Function.comp_apply, hv, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]

/-- **Every Schwartz equilibrium is a dilate.** -/
theorem velocityDilate_surjective :
    Function.Surjective (velocityDilate (d := d)) :=
  fun g => ⟨velocityDilateInv g, velocityDilate_velocityDilateInv g⟩

/-! ## The transform of the dilation -/

/-- **The dilation identity.** `𝓕(𝒟f⁰)(ξ) = 𝓕f⁰((2π)⁻¹·ξ)`.

One substitution `v ↦ (2π)⁻¹w` in the Fourier integral: the character's exponent
`−2πi⟪(2π)v, (2π)⁻¹ξ⟫ = −2πi⟪v,ξ⟫` is what fixes the dilation factor, and the Haar Jacobian
`MeasureTheory.Measure.integral_comp_smul` cancels the `(2π)^d` carried by `𝒟`. -/
theorem fourier_velocityDilate (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    𝓕 (velocityDilate f0 : EuclideanSpace ℝ (Fin d) → ℂ) xi
      = 𝓕 (f0 : EuclideanSpace ℝ (Fin d) → ℂ) (((2 * Real.pi)⁻¹ : ℝ) • xi) := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  set F : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
    Real.fourierChar (-(inner ℝ w (((2 * Real.pi)⁻¹ : ℝ) • xi) : ℝ)) • f0 w with hF
  have hinner : ∀ v : EuclideanSpace ℝ (Fin d),
      (inner ℝ ((2 * Real.pi : ℝ) • v) (((2 * Real.pi)⁻¹ : ℝ) • xi) : ℝ)
        = (inner ℝ v xi : ℝ) := by
    intro v
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hpi), one_mul]
  have hkey : ∀ v : EuclideanSpace ℝ (Fin d),
      F ((2 * Real.pi : ℝ) • v)
        = Real.fourierChar (-(inner ℝ v xi : ℝ)) • f0 ((2 * Real.pi : ℝ) • v) := by
    intro v
    rw [hF]
    simp only [hinner v]
  have hcs := MeasureTheory.Measure.integral_comp_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) F (2 * Real.pi)
  rw [finrank_euclideanSpace_fin] at hcs
  rw [Real.fourier_eq, Real.fourier_eq]
  have hL : (∫ v : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (-(inner ℝ v xi : ℝ)) • (velocityDilate f0 : _ → ℂ) v)
      = ((((2 * Real.pi) ^ d : ℝ)) : ℂ) *
          ∫ v : EuclideanSpace ℝ (Fin d), F ((2 * Real.pi : ℝ) • v) := by
    refine Eq.trans (MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun v => ?_)) (MeasureTheory.integral_const_mul _ _)
    simp only [hkey, velocityDilate_apply, mul_smul_comm]
  have hne : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := by positivity
  have hcs' : (∫ v : EuclideanSpace ℝ (Fin d), F ((2 * Real.pi : ℝ) • v))
      = (((((2 * Real.pi) ^ d : ℝ))⁻¹ : ℝ) : ℂ) * ∫ w : EuclideanSpace ℝ (Fin d), F w := by
    rw [hcs, abs_of_pos (by positivity : (0:ℝ) < ((2 * Real.pi) ^ d)⁻¹)]
    exact Complex.real_smul
  rw [hL, hcs', ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul, hF]

/-- **The two conventions, reconciled.** Mathlib's transform of the dilated equilibrium **is** this
repository's own velocity analysis of the undilated one, as functions, with no constant. -/
theorem fourier_velocityDilate_eq_velocityAnalysis
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    𝓕 (velocityDilate f0 : EuclideanSpace ℝ (Fin d) → ℂ)
      = velocityAnalysis (f0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
  funext xi
  rw [velocityAnalysis_eq_fourier, fourier_velocityDilate]

/-- **How to read the hypotheses at a dilated equilibrium.** `Limit.schwartzProfile` of `𝒟f⁰` is,
on the chart, this repository's own `Limit.velocityAnalysis` of `f⁰` — so the `L²` and moment
hypotheses of the public theorems, instantiated at `velocityDilate f⁰`, are conditions on `f⁰` in
the source's own `2π`-free convention, and the `(2π)^{|α|}` that
`Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment` records against Mathlib's transform is not
an extra cost here. -/
theorem schwartzProfile_velocityDilate (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    schwartzProfile (velocityDilate f0)
      = fun zeta : X d =>
          velocityAnalysis (f0 : EuclideanSpace ℝ (Fin d) → ℂ) (xToEuclidean zeta) := by
  funext zeta
  rw [schwartzProfile_apply, ← fourier_velocityDilate_eq_velocityAnalysis]

/-! ## The inversion hypotheses, discharged from the Schwartz hypothesis -/

/-- The third hypothesis of `Limit.velocitySynthesis_velocityAnalysis`, for Schwartz data.

`velocitySynthesis f⁰` is a constant times `𝓕(𝒟f⁰)` read at `−v` (`velocitySynthesis_eq_fourier`
composed with the dilation identity), and the Fourier transform of a Schwartz map is Schwartz,
hence integrable; reflection preserves that. -/
theorem integrable_velocitySynthesis_schwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    Integrable (velocitySynthesis (f0 : EuclideanSpace ℝ (Fin d) → ℂ)) volume := by
  have hrw : velocitySynthesis (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
      = fun v : EuclideanSpace ℝ (Fin d) => (velocitySynthesisNormalization d : ℂ) *
          𝓕 (velocityDilate f0 : EuclideanSpace ℝ (Fin d) → ℂ) (-v) := by
    funext v
    rw [velocitySynthesis_eq_fourier, fourier_velocityDilate, smul_neg]
  rw [hrw]
  have h1 : Integrable
      ((𝓕 (velocityDilate f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
        EuclideanSpace ℝ (Fin d) → ℂ) volume :=
    (𝓕 (velocityDilate f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ).integrable
  rw [SchwartzMap.fourier_coe] at h1
  exact (h1.comp_neg).const_mul _

/-- **The inversion at the dilated equilibrium**: the synthesis of `𝓕(𝒟f⁰)` is `f⁰` itself, not a
rescaled proxy. This is `Limit.velocitySynthesis_velocityAnalysis` with all three of its hypotheses
discharged from the Schwartz hypothesis. -/
theorem velocitySynthesis_fourier_velocityDilate
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    velocitySynthesis (𝓕 (velocityDilate f0 : EuclideanSpace ℝ (Fin d) → ℂ)) v = f0 v := by
  rw [fourier_velocityDilate_eq_velocityAnalysis]
  exact velocitySynthesis_velocityAnalysis f0.continuous f0.integrable
    (integrable_velocitySynthesis_schwartz f0) v

/-! ## The reconstruction of the equilibrium -/

/-- Scalars pass through the velocity synthesis. Unconditional — `integral_const_mul` holds at the
Bochner integral's junk value too, the same reason `Limit.profileReconstruction_const_mul` is
unconditional. -/
theorem velocitySynthesis_const_mul (c : ℂ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    velocitySynthesis (fun eta => c * g eta) v = c * velocitySynthesis g v := by
  have hint : (∫ eta : EuclideanSpace ℝ (Fin d), (c * g eta) * velocityMode eta v)
      = c * ∫ eta : EuclideanSpace ℝ (Fin d), g eta * velocityMode eta v :=
    Eq.trans (MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun eta => by ring))
      (MeasureTheory.integral_const_mul _ _)
  rw [velocitySynthesis_def, velocitySynthesis_def, hint]
  ring

/-- **The equilibrium's own reconstruction, evaluated.**

    profileReconstruction (analyticMomentFamilyOfSchwartz g 0) z v
      = (fourierModeNormalization d)·velocitySynthesis (𝓕 g) v ,

for every Schwartz `g`, every mode base point `z` and every `v`. Unconditional: the family is
supported at the zero mode (`Limit.momentFamilyOfProfile_of_ne`), so the lattice series collapses
through `Limit.latticeProfile_homogeneous` with no summability side condition, and
`Limit.analyticMomentFamilyOfSchwartz_zero_zero` identifies what is left.

This is the lemma `MATH-R10-competitor-coefficient-convention` reports as absent; note that its
right-hand side is `velocitySynthesis (𝓕 g)`, **not** `g` — the register's point exactly. -/
theorem profileReconstruction_analyticMomentFamilyOfSchwartz
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (analyticMomentFamilyOfSchwartz g 0) z v
      = (fourierModeNormalization d : ℂ) *
          velocitySynthesis (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ)) v := by
  have hprof : latticeProfile (analyticMomentFamilyOfSchwartz g 0) z
      = fun eta =>
          (fourierModeNormalization d : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) eta := by
    funext eta
    rw [latticeProfile_homogeneous (b := analyticMomentFamilyOfSchwartz g 0)
        (fun k hk eta => momentFamilyOfProfile_of_ne (schwartzProfile g) 0 hk eta) z eta,
      analyticMomentFamilyOfSchwartz_zero_zero]
  rw [profileReconstruction_def, hprof, velocitySynthesis_const_mul]

/-- **The capstone.** At the dilated equilibrium the reconstruction is the literal `f⁰`, up to the
mode normalization the public clause already divides out. -/
theorem profileReconstruction_velocityDilate
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) z v
      = (fourierModeNormalization d : ℂ) * f0 v := by
  rw [profileReconstruction_analyticMomentFamilyOfSchwartz,
    velocitySynthesis_fourier_velocityDilate]

/-- **The public clause's equilibrium summand is literally `f⁰(v)`.**

This is the exact subterm that `Limit.classicalSolution_zero_of_regInit` and
`Limit.globalClassicalSolution_zero` put in front of the perturbation, so instantiating any of the
five public assembly theorems at `velocityDilate f⁰` and rewriting with this lemma turns their
initial-trace clause into `F(0,x,v) = f⁰(v) + (fourierModeNormalization d)⁻¹·(perturbation)`, with
the source's own `f⁰` and no proxy. -/
theorem equilibriumSummand_velocityDilate
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    (fourierModeNormalization d : ℂ)⁻¹ *
        profileReconstruction (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0)
          (0 : X d) v
      = f0 v := by
  rw [profileReconstruction_velocityDilate, ← mul_assoc,
    inv_mul_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]

end Limit

end LandauDamping
