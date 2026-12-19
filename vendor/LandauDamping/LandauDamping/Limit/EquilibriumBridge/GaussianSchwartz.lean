import LandauDamping.Limit.EquilibriumBridge.SchwartzDatum
import LandauDamping.Limit.EquilibriumBridge.SmallGaussian
import AnalysisBase.HarmonicAnalysis.GaussianSchwartz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A genuine `SchwartzMap` through `SchwartzDatum.lean`'s interface

`EquilibriumBridge/SchwartzDatum.lean` retypes `thm:MV`'s equilibrium hypothesis over a physical
`f⁰ : 𝓢(ℝ^d_v, ℂ)`, and `Parameters/PublicBridge.lean` consumes it — but until this file **no
`SchwartzMap` term had ever been fed through that interface**.
`EquilibriumBridge/SmallGaussian.lean` does exhibit a nondegenerate equilibrium class, yet it does
so directly at the Fourier-moment level,
at the coefficient family `Limit.gaussianMomentFamily`, never through a physical-space Schwartz
function. This file connects the two.

## The Fourier normalisation, pinned

Mathlib's `𝓕 g (w) = ∫ e^{−2πi⟨v,w⟩} g(v) dv`, so a Gaussian is **not** self-dual at width `1`:
`fourier_gaussian_innerProductSpace` gives `𝓕 (e^{−b‖·‖²})(w) = (π/b)^{d/2} e^{−π²‖w‖²/b}`. The
already-landed profile is `Volterra.Resolvent.witnessGaussian d η = e^{−‖η‖²/2}`, which forces
`π²/b = 1/2`, i.e. **`b = 2π²`**, and then the prefactor is `(2π)^{−d/2}`. Multiplying it away, the
physical equilibrium is

    physicalGaussian d (v) = (2π)^{d/2}·e^{−2π²‖v‖²},   𝓕 (physicalGaussian d) = witnessGaussian d

*exactly* — no residual constant. That is `AnalysisBase`'s Gaussian Schwartz map
`GaussianSchwartz.velocityGaussianSchwartz τ` at the single width `τ = 1/(8π²)`
(`gaussianWitnessWidth`), where its own heat-kernel normalisation `(4πτ)^{−d/2}` *is* `(2π)^{d/2}`.
The identity is the sharp form of the statement "a probability density has `𝓕(0) = 1`".

## What is reused rather than re-derived

Everything analytic. Once `schwartzProfile (physicalGaussianWitness d c) = c·witnessGaussianX d`
is in hand (`schwartzProfile_physicalGaussianWitness`), the whole family collapses onto
`SmallGaussian.lean`'s scaled Gaussian family
(`analyticMomentFamilyOfSchwartz_physicalGaussianWitness`), so `hfin` comes from
`Limit.integrable_analyticWeight_sq_gaussianMomentFamily` and `hmom` from
`Limit.physicalMomentSum_scaledGaussian`'s degree-1 homogeneity. No integrability estimate is
proved here.

## The one new scale, and why `smallGaussianScale` cannot be reused verbatim

`Limit.smallGaussianScale` divides `bridgeDelta0 d q λ₀ C_W` by `1 + physicalMomentSum … λ₀ …` at a
**single** radius, which is right when the datum is delivered at the same radius at which the moment
bound is read. Through `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` the two radii differ —
the moment sum is read at cleanLD's `λ₀`, the class is delivered at `λ < λ₀`, and `bridgeDelta0` is
not monotone in its radius argument (it carries `Csup d q λ 1 0` and `e^{λ}` in the denominator and
`λ²` in the numerator). `schwartzGaussianScale` is therefore the two-radius scale
`bridgeDelta0 d q λ C_W / (1 + physicalMomentSum (q+1) λ₀ (gaussianMomentFamily d))`; its proof is
`physicalMomentSum_scaledGaussian` verbatim, not a new estimate.

## Interval and regime

No time variable, no `ε`. Every dimension `d`, every Sobolev order `q` with `d < 2q` (cleanLD's
`M₀ > d/2 + 1` at `M₀ = q+1`), every pair of radii `0 < λ < λ₀` with `P.lam1 < λ` (cleanLD's own
`λ₀ > λ₁ > λ₂ > 0`), every potential `W` and every real `C_W`.

## Faithfulness

`exact`, as an inhabitation witness with no source label — the convention of
`EquilibriumBridge/PhysicalDatum.lean` and `EquilibriumBridge/SmallGaussian.lean`. Nothing here
weakens `thm:MV`; it exhibits one physical equilibrium satisfying its hypotheses.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff FourierTransform RealInnerProductSpace

variable {d : ℕ}

/-! ## The width that makes Mathlib's transform land on `witnessGaussian` -/

/-- **The one width.** `τ = 1/(8π²)`, the unique heat-kernel time at which
`GaussianSchwartz.velocityGaussianSchwartz τ` — whose value is `(4πτ)^{−d/2}e^{−‖v‖²/(4τ)}` —
Fourier-transforms, in Mathlib's `e^{−2πi⟨v,w⟩}` normalisation, to `e^{−‖w‖²/2}` on the nose. -/
noncomputable def gaussianWitnessWidth : ℝ := 1 / (8 * Real.pi ^ 2)

theorem gaussianWitnessWidth_pos : 0 < gaussianWitnessWidth := by
  rw [gaussianWitnessWidth]
  positivity

/-- The physical equilibrium, as a genuine element of Mathlib's Schwartz space. -/
noncomputable def physicalGaussian (d : ℕ) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  GaussianSchwartz.velocityGaussianSchwartz gaussianWitnessWidth gaussianWitnessWidth_pos

/-- `physicalGaussian d (v) = (2π)^{d/2}e^{−2π²‖v‖²}`: the heat-kernel prefactor at
`τ = 1/(8π²)`, evaluated. -/
theorem physicalGaussian_apply (v : EuclideanSpace ℝ (Fin d)) :
    (physicalGaussian d) v
      = (((2 * Real.pi) ^ ((d : ℝ) / 2)
          * Real.exp (-(2 * Real.pi ^ 2) * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith
  have hbase : 4 * Real.pi * gaussianWitnessWidth = (2 * Real.pi)⁻¹ := by
    rw [gaussianWitnessWidth]
    field_simp
    ring
  have hexp : -‖v‖ ^ 2 / (4 * gaussianWitnessWidth) = -(2 * Real.pi ^ 2) * ‖v‖ ^ 2 := by
    rw [gaussianWitnessWidth]
    field_simp
    ring
  have hpow : ((2 * Real.pi)⁻¹) ^ (-(d : ℝ) / 2) = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [Real.inv_rpow h2pi.le, show (-(d : ℝ) / 2) = -((d : ℝ) / 2) by ring,
      Real.rpow_neg h2pi.le, inv_inv]
  rw [physicalGaussian, GaussianSchwartz.velocityGaussianSchwartz_apply, hbase, hexp, hpow]

/-! ## The transform, in closed form -/

/-- A complex constant passes through Mathlib's Fourier integral. -/
theorem fourier_const_mul (c : ℂ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (w : EuclideanSpace ℝ (Fin d)) : 𝓕 (fun v => c * f v) w = c * 𝓕 f w := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) => c * f v) = c • f := by
    funext v
    rfl
  rw [hfun]
  exact congrFun (VectorFourier.fourierIntegral_const_smul (E := ℂ) Real.fourierChar volume
    (innerₗ (EuclideanSpace ℝ (Fin d))) f c) w

/-- **The normalisation, proved.** `𝓕 (physicalGaussian d) = witnessGaussian d`, with **no**
residual constant: Mathlib's `(π/b)^{d/2}` at `b = 2π²` is `(2π)^{−d/2}`, which cancels the
heat-kernel prefactor. -/
theorem fourier_physicalGaussian (w : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((physicalGaussian d : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
        EuclideanSpace ℝ (Fin d) → ℂ) w = Volterra.Resolvent.witnessGaussian d w := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith
  set b : ℂ := ((2 * Real.pi ^ 2 : ℝ) : ℂ) with hbdef
  have hbre : 0 < b.re := by
    rw [hbdef, Complex.ofReal_re]
    positivity
  -- the physical Gaussian, in Mathlib's `cexp (−b‖v‖²)` shape
  have hcoe : ((physicalGaussian d : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
      EuclideanSpace ℝ (Fin d) → ℂ)
      = fun v => (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
          * Complex.exp (-b * (‖v‖ : ℂ) ^ 2) := by
    funext v
    have harg : ((-(2 * Real.pi ^ 2) * ‖v‖ ^ 2 : ℝ) : ℂ) = -b * (‖v‖ : ℂ) ^ 2 := by
      rw [hbdef]
      push_cast
      ring
    rw [physicalGaussian_apply, Complex.ofReal_mul, Complex.ofReal_exp, harg]
  -- Mathlib's prefactor `(π/b)^{d/2}`, back on the real line
  have hquot : ((Real.pi : ℝ) : ℂ) / b = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hbdef]
    push_cast
    field_simp
  have hpowc : (((1 / (2 * Real.pi) : ℝ) : ℂ)) ^ (((d : ℕ) : ℂ) / 2)
      = (((1 / (2 * Real.pi)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity) ((d : ℝ) / 2)]
    push_cast
    ring_nf
  have hprod : ((2 * Real.pi) ^ ((d : ℝ) / 2)) * ((1 / (2 * Real.pi)) ^ ((d : ℝ) / 2))
      = 1 := by
    rw [← Real.mul_rpow h2pi.le (by positivity), mul_one_div_cancel h2pi.ne', Real.one_rpow]
  have hexp : -((Real.pi : ℝ) : ℂ) ^ 2 * ((‖w‖ : ℝ) : ℂ) ^ 2 / b
      = ((-(‖w‖ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [hbdef]
    push_cast
    field_simp
  rw [hcoe, fourier_const_mul, fourier_gaussian_innerProductSpace hbre w,
    finrank_euclideanSpace_fin, hquot, hpowc, hexp, ← Complex.ofReal_exp,
    Volterra.Resolvent.witnessGaussian_apply, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_assoc, hprod, one_mul]

/-! ## The scaled physical witness and its profile -/

/-- **The physical equilibrium at scale `c`**: a genuine `SchwartzMap`, namely the real multiple
`c·physicalGaussian d`. The scale is the smallness knob cleanLD's `δ₀` asks for; it is carried on
the physical function rather than on the moment family, which is the whole point of this file. -/
noncomputable def physicalGaussianWitness (d : ℕ) (c : ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  (c : ℂ) • physicalGaussian d

theorem physicalGaussianWitness_apply (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (physicalGaussianWitness d c) v = (c : ℂ) * (physicalGaussian d) v := rfl

/-- **Checkpoint 1**: the `SchwartzDatum.lean` profile of the physical witness, in closed form
against the already-landed `Limit.witnessGaussianX`. -/
theorem schwartzProfile_physicalGaussianWitness (c : ℝ) :
    schwartzProfile (physicalGaussianWitness d c) = fun ζ => (c : ℂ) * witnessGaussianX d ζ := by
  funext ζ
  have hcoe : ((physicalGaussianWitness d c : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
      EuclideanSpace ℝ (Fin d) → ℂ)
      = fun v => (c : ℂ) * (physicalGaussian d) v := by
    funext v
    rfl
  rw [schwartzProfile_apply, hcoe, fourier_const_mul, fourier_physicalGaussian, witnessGaussianX]

/-- A complex constant passes through `momentFamilyOfProfile`, fibre by fibre. -/
theorem momentFamilyOfProfile_const_mul (c : ℂ) {G : X d → ℂ} (hG : ContDiff ℝ ∞ G) :
    momentFamilyOfProfile (fun ζ => c * G ζ)
      = fun α k η => c * momentFamilyOfProfile G α k η := by
  funext α k η
  rw [momentFamilyOfProfile_apply, momentFamilyOfProfile_apply,
    iteratedCoordDerivX_const_mul_complex α c hG, Complex.real_smul, Complex.real_smul]
  ring

/-- **The two developments meet.** The moment family `SchwartzDatum.lean` builds from the physical
Schwartz witness **is** `SmallGaussian.lean`'s scaled Gaussian family — so every bound proved there
applies here with no re-derivation. -/
theorem analyticMomentFamilyOfSchwartz_physicalGaussianWitness (c : ℝ) :
    analyticMomentFamilyOfSchwartz (physicalGaussianWitness d c)
      = scaledGaussianMomentFamily d c := by
  rw [analyticMomentFamilyOfSchwartz, schwartzProfile_physicalGaussianWitness,
    momentFamilyOfProfile_const_mul (c : ℂ) (contDiff_witnessGaussianX d)]
  funext α k η
  rw [scaledGaussianMomentFamily_apply, gaussianMomentFamily_eq_momentFamilyOfProfile]

/-! ## `hfin`, by reuse -/

/-- cleanLD's displayed `L²` finiteness for the Gaussian profile itself, at every order and every
radius `0 ≤ λ₀` — the chart-side form of the landed
`Limit.integrable_analyticWeight_sq_gaussianMomentFamily`. -/
theorem analyticProfileL2_witnessGaussianX (M : ℕ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    AnalyticProfileL2 M lam0 (witnessGaussianX d) := by
  intro μ _
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have h := ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb
    (g := fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖ξ‖) * ‖gaussianMomentFamily d μ 0 ξ‖) ^ 2)).mpr
      (integrable_analyticWeight_sq_gaussianMomentFamily hlam0 μ)
  have hfun : ((fun ξ : EuclideanSpace ℝ (Fin d) =>
        (Real.exp (lam0 * ‖ξ‖) * ‖gaussianMomentFamily d μ 0 ξ‖) ^ 2) ∘ xToEuclidean)
      = fun ζ : X d => (Real.exp (lam0 * ‖xToEuclidean ζ‖)
          * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖) ^ 2 := by
    funext ζ
    have hz := congrFun (gaussianMomentFamily_zero_comp μ) ζ
    simp only [Function.comp_apply, hz, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
      one_mul]
  rw [hfun] at h
  exact h

/-- `AnalyticProfileL2` is closed under multiplication by a complex constant: the integrand picks
up `‖c‖²`. -/
theorem analyticProfileL2_const_mul (M : ℕ) (lam0 : ℝ) (c : ℂ) {G : X d → ℂ}
    (hG : ContDiff ℝ ∞ G) (h : AnalyticProfileL2 M lam0 G) :
    AnalyticProfileL2 M lam0 (fun ζ => c * G ζ) := by
  intro μ hμ
  have hd : iteratedCoordDerivX μ (fun ζ : X d => c * G ζ)
      = fun ζ : X d => c * iteratedCoordDerivX μ G ζ :=
    iteratedCoordDerivX_const_mul_complex μ c hG
  have hfun : (fun ζ : X d => (Real.exp (lam0 * ‖xToEuclidean ζ‖)
        * ‖iteratedCoordDerivX μ (fun z : X d => c * G z) ζ‖) ^ 2)
      = fun ζ : X d => ‖c‖ ^ 2
          * (Real.exp (lam0 * ‖xToEuclidean ζ‖) * ‖iteratedCoordDerivX μ G ζ‖) ^ 2 := by
    funext ζ
    rw [hd]
    simp only [norm_mul]
    ring
  rw [hfun]
  exact (h μ hμ).const_mul _

/-- **`hfin` for the physical witness**, at every order, every scale and every radius `0 ≤ λ₀`. -/
theorem analyticProfileL2_schwartzProfile_physicalGaussianWitness (M : ℕ) {lam0 : ℝ}
    (hlam0 : 0 ≤ lam0) (c : ℝ) :
    AnalyticProfileL2 M lam0 (schwartzProfile (physicalGaussianWitness d c)) := by
  rw [schwartzProfile_physicalGaussianWitness]
  exact analyticProfileL2_const_mul M lam0 (c : ℂ) (contDiff_witnessGaussianX d)
    (analyticProfileL2_witnessGaussianX M hlam0)

/-! ## `hmom`: the two-radius smallness scale -/

/-- **The smallness scale, at two radii.** `bridgeDelta0` is read at the *delivered* radius `λ`,
the moment sum at cleanLD's `λ₀`; see the module docstring for why `Limit.smallGaussianScale`'s
single-radius form does not serve here. -/
noncomputable def schwartzGaussianScale (d q : ℕ) (lam lam0 C_W : ℝ) : ℝ :=
  bridgeDelta0 d q lam C_W
    / (1 + physicalMomentSum (q + 1) lam0 (gaussianMomentFamily d))

theorem schwartzGaussianScale_pos (d q : ℕ) (hq : d < 2 * q) {lam : ℝ} (hlam : 0 < lam)
    (lam0 C_W : ℝ) : 0 < schwartzGaussianScale d q lam lam0 C_W := by
  have hS : (0 : ℝ) ≤ physicalMomentSum (q + 1) lam0 (gaussianMomentFamily d) :=
    physicalMomentSum_nonneg _ _ _
  exact div_pos (bridgeDelta0_pos d q hq hlam C_W) (by linarith)

/-- **`hmom` for the physical witness**: at that scale the moment sum read at `λ₀` is below
cleanLD's threshold read at `λ`. Degree-1 homogeneity (`physicalMomentSum_scaledGaussian`) is the
only ingredient. -/
theorem physicalMomentSum_physicalGaussianWitness_le (d q : ℕ) (hq : d < 2 * q) {lam : ℝ}
    (hlam : 0 < lam) (lam0 C_W : ℝ) :
    physicalMomentSum (q + 1) lam0
        (analyticMomentFamilyOfSchwartz
          (physicalGaussianWitness d (schwartzGaussianScale d q lam lam0 C_W)))
      ≤ bridgeDelta0 d q lam C_W := by
  set S : ℝ := physicalMomentSum (q + 1) lam0 (gaussianMomentFamily d) with hSdef
  have hS : (0 : ℝ) ≤ S := physicalMomentSum_nonneg _ _ _
  have hden : (0 : ℝ) < 1 + S := by linarith
  have hc : 0 < schwartzGaussianScale d q lam lam0 C_W :=
    schwartzGaussianScale_pos d q hq hlam lam0 C_W
  have hD : (0 : ℝ) < bridgeDelta0 d q lam C_W := bridgeDelta0_pos d q hq hlam C_W
  rw [analyticMomentFamilyOfSchwartz_physicalGaussianWitness, physicalMomentSum_scaledGaussian,
    ← hSdef, abs_of_pos hc, schwartzGaussianScale, ← hSdef, div_mul_eq_mul_div,
    div_le_iff₀ hden]
  nlinarith [hD, hS]

/-! ## Nondegeneracy -/

/-- The physical witness is not the zero Schwartz function: its value at `v = 0` is
`c·(2π)^{d/2} ≠ 0`. -/
theorem physicalGaussianWitness_ne_zero {c : ℝ} (hc : c ≠ 0) :
    physicalGaussianWitness d c ≠ 0 := by
  intro hcon
  have h0 : (physicalGaussianWitness d c) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [hcon]
    rfl
  rw [physicalGaussianWitness_apply, physicalGaussian_apply] at h0
  have hpi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hpow : (0 : ℝ) < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hpi _
  have hval : ((2 * Real.pi) ^ ((d : ℝ) / 2)
      * Real.exp (-(2 * Real.pi ^ 2) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Real.exp (-(2 * Real.pi ^ 2)
        * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) := Real.exp_pos _
    positivity
  rcases mul_eq_zero.mp h0 with h | h
  · exact hc (by exact_mod_cast h)
  · exact hval (by exact_mod_cast h)

/-! ## The deliverable -/

/-- **Checkpoint 2: `SchwartzDatum.lean`'s interface is non-vacuous, at a genuine `SchwartzMap`.**

There is a physical equilibrium `f⁰ : 𝓢(ℝ^d_v, ℂ)` — concretely `c·(2π)^{d/2}e^{−2π²‖v‖²}` — which
is nonzero, whose velocity-moment family has nonzero zeroth moment, and which satisfies the entire
hypothesis list of `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` at cleanLD's own radii.
No hypothesis on `f⁰` remains: `hfin`, `hmom` and `hdelta0` are all discharged.

Regime: every `d`, every `q` with `d < 2q`, every `0 < λ < λ₀` with `P.lam1 < λ`, every `W`, every
real `C_W`. -/
theorem nonempty_equilibriumClass_at_schwartz_gaussian {q : ℕ} (hq : d < 2 * q)
    (P : LDParameters d) (W : LatticeVec d → ℂ) (C_W : ℝ) {lam lam0 : ℝ} (hlam : 0 < lam)
    (hlt : lam < lam0) (hlam1 : P.lam1 < lam) :
    ∃ f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ, f0 ≠ 0
      ∧ analyticMomentFamilyOfSchwartz f0 0 0 ≠ 0
      ∧ Nonempty (EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)) := by
  have hlam0 : (0 : ℝ) ≤ lam0 := hlam.le.trans hlt.le
  have hc : 0 < schwartzGaussianScale d q lam lam0 C_W :=
    schwartzGaussianScale_pos d q hq hlam lam0 C_W
  refine ⟨physicalGaussianWitness d (schwartzGaussianScale d q lam lam0 C_W),
    physicalGaussianWitness_ne_zero hc.ne', ?_, ?_⟩
  · rw [analyticMomentFamilyOfSchwartz_physicalGaussianWitness]
    exact scaledGaussianMomentFamily_zero_zero_ne_zero hc.ne'
  · exact ⟨equilibriumClass_of_schwartz_of_bound_at_lam0 hq P W C_W hlam hlt hlam1 _
      (analyticProfileL2_schwartzProfile_physicalGaussianWitness (q + 1) hlam0 _)
      (physicalMomentSum_physicalGaussianWitness_le d q hq hlam lam0 C_W) le_rfl⟩

end Limit

end LandauDamping
