import LandauDamping.Physical.EquilibriumDilation
import LandauDamping.Physical.Inversion
import LandauDamping.Physical.Profile
import LandauDamping.Limit.EquilibriumBridge.SchwartzMoments
-- for `Limit.fourier_const_mul`, which lives beside the Gaussian witness because that is where it
-- was first needed; imported here rather than restated (the duplicate-declaration gate is exactly
-- the check that catches a second copy).
import LandauDamping.Limit.EquilibriumBridge.GaussianSchwartz

/-!
# The competitor's equilibrium **is** the machinery's, at the dilated Schwartz datum

`LandauDamping/Physical/Competitor.lean` and `LandauDamping/Physical/Profile.lean` state the
physical competitor the source's way: `Limit.physProfile` subtracts the **literal** `f⁰(v)`.  The
coefficient machinery carries its equilibrium as a velocity-moment family, and
`Limit.analyticMomentFamilyOfSchwartz f⁰` is *not* the family of that literal `f⁰` — it is the
family of a `2π`-dilated proxy.  `_formalization/deferrals.yaml`'s
`MATH-R10-competitor-coefficient-convention` records the two scalars that separate them:

1. a sign `(−1)^{|α|}`, from `Limit.physCoeff`'s `e^{−i⟪η,v⟫}` against the naming convention
   `∂_η^α (a 0) = i^{|α|}·a α` of `Limit.IsVelocityMomentFamily`;
2. a `2π` dilation of the velocity frequency — the substantive one.

This module closes both, **exactly**, with no weakening of any statement and no restriction of the
class of equilibria.

## How

Factor 2 is absorbed by `Limit.velocityDilate` (`Physical/EquilibriumDilation.lean`): reading the
machinery's equilibrium parameter as `𝒟f⁰ = (2π)^d f⁰(2π·)` rather than `f⁰` makes
`𝓕(𝒟f⁰) = Limit.velocityAnalysis f⁰` on the nose, which is `physCoeff`'s own velocity leg.  Since
`Limit.velocityDilate_surjective` shows `𝒟` is **onto** `𝓢(ℝ^d,ℂ)`, a theorem read at `𝒟f⁰` still
quantifies over every Schwartz equilibrium: this is a relabelling of the binder, not a narrowing.

Factor 1 is absorbed **competitor-side**, into `Limit.physCompetitorFamily`, and deliberately *not*
into `Limit.physMomentCoeff` — that would silently change the landed
`Limit.profileReconstruction_physCoeff` (the register entry says so, and the decision recorded
there is the one executed here).

## The headline

`Limit.physCompetitorFamily_schwartz`:

    physCompetitorFamily (fun _ : X d => fun v => f⁰ v) = analyticMomentFamilyOfSchwartz (𝒟f⁰)

— on the nose, at every multi-index, every mode and every velocity frequency.  So the equilibrium
that `Limit.physProfile` subtracts, spelled the source's way as the literal `f⁰`, **is** the
machinery's equilibrium family read at the dilate.  `Limit.physProfile_eq_sub_equilibriumSummand`
says the same thing in physical space: the subtracted term is exactly the equilibrium summand of
the public initial-trace clause.

## The mode normalization, made visible rather than absorbed silently

`Limit.physCompetitorFamily` carries **two** scalars over `Limit.physMomentCoeff`: `(−1)^{|α|}`
and `ν_d := Limit.fourierModeNormalization d = (2π)^{−d/2}`.  The second is not a third convention
*choice* — it is forced, and by the same identity that forces `boxCoeff`'s constant
(`Physical/Analysis.lean`'s "derived, not chosen"): `Limit.physCoeff` is normalized so that
`profileReconstruction (physCoeff u) = u`, whereas every coefficient field the machinery carries
satisfies `ν_d⁻¹·profileReconstruction b = (the physical function it represents)` — that is what
`Limit.EpsilonLimitEquationSetup.classicalSolution` divides out.  So the machinery's field of a
physical `u` is `ν_d·physCoeff u`, uniformly, and `physCompetitorFamily` is exactly that, at every
moment.  The convention Layer D should read off is therefore

    V.a t α = physCompetitorFamily (fun z v ↦ F(t, z+t·v, v) − f⁰ v) α ,
    V.f0    = physCompetitorFamily (fun _ ↦ f⁰) = analyticMomentFamilyOfSchwartz (𝒟f⁰) ,

the two legs in **one** convention — which is what `Limit.UnregProfileSolutionOn.heqn` needs, since
it pairs them inside `shearDot`/`gradVCoeff` and the equation is not scale invariant.

`physCompetitorFamily_apply` displays both scalars and `physCompetitorFamily_zero` displays the
`ν_d` alone at the zeroth moment, which is the one Layer D's *field* bridge
`Limit.physFieldOfDensity_eq_physicalField` reads — and that bridge's own `ν_d` bookkeeping,
against the competitor's `hgradW` hypothesis, is a separate open item recorded as
`MATH-R10-competitor-field-mode-normalization`.  It does not touch anything in this module.

## Regime

No time variable, no `ε`, no radius, no smallness, no class hypothesis: every statement here is
unconditional in `u` (Bochner-integral junk values included), every dimension `d`, every
multi-index, every mode, every velocity frequency.

## Faithfulness

`helper` — no labelled source statement.  This is the convention audit that lets `cleanLD.tex`'s
own `f⁰` stand, literally, in the competitor bundle.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The position analysis map of a constant -/

/-- A constant **is** a single lattice mode: `Limit.fourierMode 0` is itself the constant `ν_d`, so
`c = (ν_d⁻¹·c)·fourierMode 0`.  This is the only observation the two statements below need. -/
private theorem boxCoeff_const_aux (c : ℂ) :
    (fun _ : X d => c)
      = fun z : X d =>
        (((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * c) * fourierMode (0 : LatticeVec d) z := by
  have hne : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  funext z
  rw [fourierMode_zero]
  field_simp

/-- **The box coefficient of a constant, at the zero mode**: the constant divided by the
normalization `Limit.fourierMode` carries.

Regime: every `d`, `c`; unconditional. -/
theorem boxCoeff_const_zero (c : ℂ) :
    boxCoeff (fun _ : X d => c) (0 : LatticeVec d)
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * c := by
  rw [boxCoeff_const_aux c, boxCoeff_const_mul, boxCoeff_fourierMode]
  simp

/-- **…and it vanishes at every other mode**, by `Limit.boxCoeff_fourierMode`'s orthogonality. -/
theorem boxCoeff_const_of_ne (c : ℂ) {k : LatticeVec d} (hk : k ≠ 0) :
    boxCoeff (fun _ : X d => c) k = 0 := by
  rw [boxCoeff_const_aux c, boxCoeff_const_mul, boxCoeff_fourierMode, if_neg hk, mul_zero]

/-- **The analysis map of a position-independent profile, at the zero mode.**  What is left is
this repository's own velocity analysis, divided by `ν_d`.

Regime: every `d`, `g`, `η`; unconditional (junk values included). -/
theorem physCoeff_const_position_zero (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun _ : X d => g) (0 : LatticeVec d) eta
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * velocityAnalysis g eta := by
  rw [physCoeff_apply, boxCoeff_const_zero]

/-- **…and it is spatially homogeneous**: every nonzero mode contributes nothing. -/
theorem physCoeff_const_position_of_ne (g : EuclideanSpace ℝ (Fin d) → ℂ)
    {k : LatticeVec d} (hk : k ≠ 0) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun _ : X d => g) k eta = 0 := by
  rw [physCoeff_apply, boxCoeff_const_of_ne _ hk]

/-- `Limit.coordMonomial` and `CylinderFourier.velMonomial` are the same function — both are
`∏ⱼ vⱼ^{αⱼ}`, complexified.  Stated so that the two developments' spellings can be rewritten into
one another. -/
theorem coordMonomial_eq_velMonomial (α : Fin d → ℕ) :
    coordMonomial α = CylinderFourier.velMonomial α := rfl

/-- **The `α`-th moment's analysis map of a position-independent profile.**  Same statement as
`physCoeff_const_position_zero`, at the integrand `v^α·g`.

Regime: every `d`, `g`, `α`, `η`; unconditional. -/
theorem physMomentCoeff_const_position_zero (g : EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff (fun _ : X d => g) α (0 : LatticeVec d) eta
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹
          * velocityAnalysis (fun v => coordMonomial α v * g v) eta := by
  rw [coordMonomial_eq_velMonomial, physMomentCoeff, physCoeff_const_position_zero]

/-- **…and it too is spatially homogeneous.** -/
theorem physMomentCoeff_const_position_of_ne (g : EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ)
    {k : LatticeVec d} (hk : k ≠ 0) (eta : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff (fun _ : X d => g) α k eta = 0 := by
  rw [physMomentCoeff, physCoeff_const_position_of_ne _ hk]

/-! ## The dilation against a velocity monomial -/

/-- **The monomial rescales by `c^{|α|}` under a dilation of its argument.** -/
theorem coordMonomial_smul (c : ℝ) (α : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    coordMonomial α (c • v) = ((c : ℂ)) ^ (∑ i, α i) * coordMonomial α v := by
  have hfac : ∀ i : Fin d,
      (((c • v) i : ℝ) : ℂ) ^ (α i) = ((c : ℂ)) ^ (α i) * (((v i : ℝ)) : ℂ) ^ (α i) := by
    intro i
    have hval : ((c • v) i : ℝ) = c * v i := rfl
    rw [hval, Complex.ofReal_mul, mul_pow]
  rw [coordMonomial_apply, coordMonomial_apply, Finset.prod_congr rfl fun i _ => hfac i,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Multiplying by `v^α` commutes with the dilation, up to `(2π)^{|α|}`.**

    v^α·(𝒟f⁰)(v) = (2π)^{−|α|}·(𝒟(v^α f⁰))(v) .

This is the whole of the `(2π)^{|α|}` that
`Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment` records against Mathlib's transform: read
at a dilate it cancels, which is why the equilibrium family at `𝒟f⁰` has **no** `2π` left in it. -/
theorem coordMonomial_mul_velocityDilate (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (α : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    coordMonomial α v * velocityDilate f0 v
      = ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ)⁻¹ *
          velocityDilate (CylinderFourier.velMulCLM α f0) v := by
  have hne : ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ (∑ i, α i) := by positivity
    exact_mod_cast hpos.ne'
  have hval : velocityDilate (CylinderFourier.velMulCLM α f0) v
      = ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ) *
          (coordMonomial α v * velocityDilate f0 v) := by
    rw [velocityDilate_apply, CylinderFourier.velMulCLM_apply, velocityDilate_apply,
      ← coordMonomial_eq_velMonomial, coordMonomial_smul]
    push_cast
    ring
  rw [hval, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **The transform of the dilated moment.**

    𝓕(v^α·𝒟f⁰)(η) = (2π)^{−|α|}·velocityAnalysis(v^α f⁰)(η) .

`coordMonomial_mul_velocityDilate` moves the monomial inside the dilation, and
`Limit.fourier_velocityDilate_eq_velocityAnalysis` converts the remaining transform. -/
theorem fourier_coordMonomial_mul_velocityDilate
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (α : Fin d → ℕ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * velocityDilate f0 v) eta
      = ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ)⁻¹ *
          velocityAnalysis (fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * f0 v) eta := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * velocityDilate f0 v)
      = fun v : EuclideanSpace ℝ (Fin d) =>
        ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ)⁻¹ *
          velocityDilate (CylinderFourier.velMulCLM α f0) v := by
    funext v
    exact coordMonomial_mul_velocityDilate f0 α v
  have hcoe : ((CylinderFourier.velMulCLM α f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
        EuclideanSpace ℝ (Fin d) → ℂ)
      = fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * f0 v := by
    funext v
    rw [CylinderFourier.velMulCLM_apply, ← coordMonomial_eq_velMonomial]
  rw [hfun, fourier_const_mul, fourier_velocityDilate_eq_velocityAnalysis, hcoe]

/-! ## The capstone: the two families, reconciled -/

/-- **The equilibrium family at the dilate, in the competitor's own vocabulary.**

    analyticMomentFamilyOfSchwartz (𝒟f⁰) α k η
      = (−1)^{|α|}·ν_d·physMomentCoeff (fun _ ↦ f⁰) α k η .

Both convention factors of `MATH-R10-competitor-coefficient-convention` are visible on the right:
the sign `(−1)^{|α|}` and — *nothing else*, because the dilation has already cancelled the
`(2π)^{|α|}` that `Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment` carries against
Mathlib's transform.  The remaining `ν_d` is `Limit.boxCoeff`'s own mode normalization, not a
convention choice (module docstring).

Regime: every `d`, every Schwartz `f⁰`, every `α`, every mode `k`, every `η`; unconditional. -/
theorem analyticMomentFamilyOfSchwartz_velocityDilate_eq_physMomentCoeff
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (α : Fin d → ℕ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    analyticMomentFamilyOfSchwartz (velocityDilate f0) α k eta
      = (-1 : ℂ) ^ (∑ i, α i) * ((fourierModeNormalization d : ℝ) : ℂ)
          * physMomentCoeff (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) α k eta := by
  classical
  by_cases hk : k = 0
  · subst hk
    have hne : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
      fourierModeNormalization_ne_zero_complex d
    have h2 : ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (2 * Real.pi) ^ (∑ i, α i) := by positivity
      exact_mod_cast hpos.ne'
    have hsign : ((-(2 * Real.pi) : ℝ) : ℂ) ^ (∑ i, α i)
        = (-1 : ℂ) ^ (∑ i, α i) * ((((2 * Real.pi) ^ (∑ i, α i) : ℝ)) : ℂ) := by
      push_cast
      rw [← mul_pow]
      ring_nf
    rw [analyticMomentFamilyOfSchwartz_eq_fourier_moment,
      fourier_coordMonomial_mul_velocityDilate, physMomentCoeff_const_position_zero, hsign]
    field_simp
  · rw [analyticMomentFamilyOfSchwartz,
      momentFamilyOfProfile_of_ne (schwartzProfile (velocityDilate f0)) α hk eta,
      physMomentCoeff_const_position_of_ne _ α hk, mul_zero]

/-! ## The competitor's velocity-moment family -/

/-- **The physical competitor's velocity-moment family.**

    physCompetitorFamily u α k η = ν_d·(−1)^{|α|}·physMomentCoeff u α k η .

The two scalars are exactly the two the coefficient machinery's conventions demand of a family
built out of `Limit.physCoeff`, and they are carried **here** rather than inside
`Limit.physMomentCoeff`: absorbing the sign into `physMomentCoeff`'s definition would silently
change the landed `Limit.profileReconstruction_physCoeff`
(`MATH-R10-competitor-coefficient-convention`, factor (1); the decision recorded there is to absorb
competitor-side, and this is it).

Regime: every `d`, `u`, `α`, `k`, `η`; unconditional. -/
def physCompetitorFamily (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  fun α k eta =>
    ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i) * physMomentCoeff u α k eta

theorem physCompetitorFamily_apply (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily u α k eta
      = ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i)
          * physMomentCoeff u α k eta := rfl

/-- **The zeroth moment**, where the field bridge reads the family: the sign is `1` and what is
left is `ν_d·physCoeff u`. -/
theorem physCompetitorFamily_zero (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physCompetitorFamily u 0
      = fun k eta => ((fourierModeNormalization d : ℝ) : ℂ) * physCoeff u k eta := by
  funext k eta
  rw [physCompetitorFamily_apply, physMomentCoeff_zero]
  simp

/-- **The headline.**  The competitor's family of the **literal** equilibrium `f⁰` — the very
function `Limit.physProfile` subtracts — **is** the machinery's equilibrium family read at the
dilate `𝒟f⁰`, on the nose: no sign, no `2π`, no normalization left over.

Together with `Limit.velocityDilate_surjective` (the dilation is onto `𝓢(ℝ^d,ℂ)`), this is what
makes "read the machinery's equilibrium at `𝒟f⁰`" a relabelling of the equilibrium binder rather
than a restriction of the class of equilibria covered.

Regime: every `d`, every Schwartz `f⁰`; unconditional. -/
theorem physCompetitorFamily_schwartz (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    physCompetitorFamily (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v)
      = analyticMomentFamilyOfSchwartz (velocityDilate f0) := by
  funext α k eta
  rw [physCompetitorFamily_apply,
    analyticMomentFamilyOfSchwartz_velocityDilate_eq_physMomentCoeff]
  ring

/-- **An independent check that the sign is the right one.**  The competitor's family of the
literal equilibrium satisfies the naming convention `∂_η^α(a 0) = i^{|α|}·a α` — and it is proved
*not* by redoing the differentiation under the integral, but by transporting
`Limit.isVelocityMomentFamily_schwartz` across `physCompetitorFamily_schwartz`.  So the
`(−1)^{|α|}` absorbed into `physCompetitorFamily` is confirmed against a landed theorem that knows
nothing about `Limit.physCoeff`.

Regime: every `d`, every Schwartz `f⁰`; all multi-indices, all modes. -/
theorem isVelocityMomentFamily_physCompetitorFamily_schwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    IsVelocityMomentFamily
      (physCompetitorFamily (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v)) := by
  rw [physCompetitorFamily_schwartz]
  exact isVelocityMomentFamily_schwartz (velocityDilate f0)

/-- The truncated form, which is the field `Limit.UnregProfileSolutionOn.hvel` actually asks for. -/
theorem isVelocityMomentFamilyOn_physCompetitorFamily_schwartz
    (S : Finset (Fin d → ℕ)) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    IsVelocityMomentFamilyOn S
      (physCompetitorFamily (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v)) :=
  isVelocityMomentFamilyOn_of_full S (isVelocityMomentFamily_physCompetitorFamily_schwartz f0)

/-! ## In physical space: what the competitor's profile subtracts -/

/-- **The competitor subtracts exactly the public clause's equilibrium summand.**

`Limit.physProfile` is written the source's way, `g(t,z,v) = f(t, z+t·v, v) − f⁰(v)`, and the term
it subtracts is — literally, by `Limit.equilibriumSummand_velocityDilate` — the equilibrium summand
of the initial-trace clause of the public assembly theorems, read at `𝒟f⁰`.

This is the physical-space companion of `physCompetitorFamily_schwartz`, and it is what the
uniqueness clause needs in order to compare against the same equilibrium the existence clause
produces.

Regime: every `d`, every Schwartz `f⁰`, every `F`, `t`, `z`, `v`; unconditional. -/
theorem physProfile_eq_sub_equilibriumSummand
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    physProfile f0 F t z v
      = F t (z + t • euclideanToX v) v
        - ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ *
            profileReconstruction
              (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0) (0 : X d) v := by
  rw [physProfile_def, equilibriumSummand_velocityDilate]

end

end Limit

end LandauDamping
