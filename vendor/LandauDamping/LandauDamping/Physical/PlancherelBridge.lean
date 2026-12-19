import LandauDamping.Physical.CoeffRegularity
import LandauDamping.Physical.TorusDescent
import LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.CoeffIntegral

/-!
# The mixed Plancherel bridge: `Limit.physCoeff` **is** `FieldTrace.coeffFieldOf`

`AnalysisBase` owns the mixed Fourier isometry
`CylinderFourier.Fcyl d n : CylinderL2 d n ≃ₗᵢ[ℂ] CoeffL2 d n`, and this repository re-exports
its Parseval identity as `FieldTrace.parseval_mixed`:

    ∑ₖ ∫_η ‖ĥ_k(η)‖² dη = ‖h‖²_{L²} ,   with Plancherel constant `1`.

What was missing — and what this module supplies — is not a theorem about Fourier analysis but
an **identification**: nothing said that the physical layer's own analysis map
`Limit.physCoeff` is `FieldTrace.coeffFieldOf` of the `L²` element the function represents.
That is `MATH-R10-mixed-plancherel-bridge`, and it is what lets the size fields of
`Limit.UnregClassOn` (blueprint items 19.21–19.23) be paid for with a landed isometry instead of
with a pointwise `L¹` envelope.

## ⚠ The bridge is a **dilation**, not a scalar multiple

This is the trap the register entry names explicitly, and it is the same one that
`AnalysisBase`'s `coeFn_Fcyl_slice_eq_fourierIntegral` discloses as its divergence **A1**.

* `Limit.velocityAnalysis` integrates against `e^{-i⟪ξ,v⟫}` (this repository's `2π`-free
  convention);
* Mathlib's `𝓕`, which is what `Fcyl`'s coefficient computes, integrates against
  `e^{-2πi⟪v,η⟫}`.

The two are **not** related by a constant: `velocityAnalysis g ξ = 𝓕 g ((2π)⁻¹ · ξ)`
(`Limit.velocityAnalysis_eq_fourier`).  So the honest statement of the bridge precomposes with
the dilation, and this module states it in the direction that needs **no** transfer of an
almost-everywhere hypothesis across the dilation:

    ν_d · physCoeff u k (2π · η)  =  coeffFieldOf F k η      (a.e. in `η`, exactly in `k`)

with `ν_d = fourierModeNormalization d = (2π)^{d/2}`.  Anyone who writes this as a scalar
multiple of `coeffFieldOf F k ξ` has introduced an error.

## The Plancherel constant, and where each factor of `2π` comes from

`mixedCoeffSquare_physCoeff` is

    ∑ₖ ∫_ξ ‖physCoeff u k ξ‖² dξ = (2π)^d · ∫_{Q_d × ℝ^d} ‖u‖² ,

and the constant `(2π)^d` is **not** free bookkeeping — it is forced, and it decomposes cleanly
into one factor per leg:

* the **position** leg is an isometry with constant `1`.  `Limit.boxCoeff u k`
  is `(2π)^{-d/2}∫_{Q_d} u e^{-i⟪k,x⟫}dx` (the `(2π)^{d/2}(2π)^{-d}` of its definition),
  so `∑ₖ‖boxCoeff u k‖² = ∫_{Q_d}‖u‖²` exactly.  That normalization was fixed by an unrelated
  requirement — that `Limit.latticeProfile` invert it — so this is a check, not a choice.
* the **velocity** leg contributes the whole `(2π)^d`, because `Limit.velocityAnalysis` is the
  *unnormalized* transform `∫ g(v)e^{-i⟪ξ,v⟫}dv`, for which `∫‖ĝ‖² = (2π)^d∫‖g‖²`.

Internally the proof passes through `‖F‖²_{L²(𝕋^d × ℝ^d)} = (2π)^{-d}‖u‖²_{L²(Q_d × ℝ^d)}`,
whose `(2π)^{-d}` is `AnalysisBase`'s own disclosed `F0` divergence (mass-one torus against a
box of mass `(2π)^d`) and again not a Plancherel constant; it is cancelled by one of the two
factors `ν_d^{-2} = (2π)^d` and `(2π)^d` (the dilation's Jacobian) that the bridge contributes.

## Main declarations

* `Limit.exists_continuous_cylinderDescent` — the joint descent: a continuous, fibrewise
  `2π`-periodic `u` on `Q_d × ℝ^d` is the pullback of a continuous function on the cylinder.
* `Limit.exists_cylinderL2_rep` — the `L²` representative, produced from `MemLp` rather than
  assumed (the "`L²`-representative gap" recorded in `RegularizedVP/ProfileGWP/Surfaces.lean`).
* `Limit.physCoeff_dilate_ae_eq_coeffFieldOf` — **the bridge.**
* `Limit.lintegral_comp_smul_euclidean` — the dilation's Jacobian in `ℝ≥0∞`.
* `Limit.mixedCoeffSquare_physCoeff` — **the mixed Plancherel identity for `physCoeff`**, with
  constant `(2π)^d` against the box `L²` norm, stated with `∫⁻ ‖·‖ₑ²` on both sides so that no
  finiteness hypothesis is needed.

## Regime

Every dimension `d`; every `u : Q_d × ℝ^d → ℂ` that is continuous, fibrewise `2π`-periodic in
position, integrable, and `L²`.  No Vlasov equation, field, or profile class appears.

## Fidelity

Helpers throughout; no source label, hence no `alignment:` row.  Register entry:
`MATH-R10-mixed-plancherel-bridge` (closed by this module).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

-- Same local priority bump `Physical/CoeffRegularity.lean` carries: without it the
-- `SecondCountableTopologyEither` side condition on `AEStronglyMeasurable` reports a
-- (deterministic) typeclass timeout on the product `X d × ℝ^d`.
attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## The joint descent to the cylinder -/

/-- **The joint descent.**  A continuous function on `Q_d × ℝ^d` that is `2π`-periodic in the
position variable *for each fixed velocity* is the pullback, along the position quotient, of a
continuous function on the cylinder `𝕋^d × ℝ^d`.

The position leg is `Limit.isOpenQuotientMap_boxToTorus`; the velocity leg is the identity, and
a product of open quotient maps is an open quotient map, hence a quotient map — which is exactly
what makes the descended function continuous as soon as its pullback is.

Regime: every `d`, every continuous fibrewise-periodic `u`. -/
theorem exists_continuous_cylinderDescent {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
    (hp : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v) :
    ∃ U : Cylinder d d → ℂ, Continuous U ∧
      ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
        U (Internal.TorusBox.boxToTorus x, v) = u x v := by
  classical
  have hU : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      u (Classical.choose
          (boxToTorus_surjective d (Internal.TorusBox.boxToTorus x))) v = u x v := by
    intro x v
    obtain ⟨m, hm⟩ := (boxToTorus_eq_iff _ _).mp
      (Classical.choose_spec (boxToTorus_surjective d (Internal.TorusBox.boxToTorus x)))
    calc u (Classical.choose
            (boxToTorus_surjective d (Internal.TorusBox.boxToTorus x))) v
        = u (Classical.choose
              (boxToTorus_surjective d (Internal.TorusBox.boxToTorus x)) + twoPiShift m) v :=
          (hp v m _).symm
      _ = u x v := by rw [← hm]
  refine ⟨fun q => u (Classical.choose (boxToTorus_surjective d q.1)) q.2, ?_, hU⟩
  have hquot : Topology.IsQuotientMap
      (Prod.map (Internal.TorusBox.boxToTorus (d := d))
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
    ((isOpenQuotientMap_boxToTorus d).prodMap IsOpenQuotientMap.id).isQuotientMap
  rw [hquot.continuous_iff]
  exact hc.congr fun p => (hU p.1 p.2).symm

/-! ## The `L²` representative -/

/-- **The `L²` representative, produced rather than assumed.**  A continuous, fibrewise
`2π`-periodic `u` that lies in `L²(Q_d × ℝ^d)` determines an element of `AnalysisBase`'s
`CylinderL2 d d`, together with a continuous representative of it that pulls back to `u`
*pointwise* (not merely a.e.) — which is what the coefficient identifications need.

The transfer of `MemLp` across the position quotient is `Internal.TorusBox.map_boxToCylinder`:
the pushforward is `(2π)^d` times the cylinder measure, and a positive finite rescaling of a
measure does not change `L²`-membership.

Regime: every `d`; `u` continuous, fibrewise periodic, `L²`. -/
theorem exists_cylinderL2_rep {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
    (hp : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hmem : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) 2
      (physProdMeasure d)) :
    ∃ (U : Cylinder d d → ℂ) (F : CylinderL2 d d),
      Continuous U
        ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
            U (Internal.TorusBox.boxToTorus x, v) = u x v)
        ∧ (F : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] U := by
  obtain ⟨U, hUc, hUu⟩ := exists_continuous_cylinderDescent hc hp
  have hc0 : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hcne : ENNReal.ofReal ((2 * Real.pi) ^ d) ≠ 0 := by
    simpa using (ENNReal.ofReal_pos.mpr hc0).ne'
  have hctop : ENNReal.ofReal ((2 * Real.pi) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfun : (U ∘ Internal.TorusBox.boxToCylinder d d)
      = fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2 := by
    funext p
    exact hUu p.1 p.2
  have hcomp : MemLp (U ∘ Internal.TorusBox.boxToCylinder d d) 2
      (Internal.TorusBox.boxCylinderMeasure d d) := by
    rw [hfun]
    exact hmem
  have hU2map : MemLp U 2 (Measure.map (Internal.TorusBox.boxToCylinder d d)
      (Internal.TorusBox.boxCylinderMeasure d d)) := by
    rw [memLp_map_measure_iff hUc.aestronglyMeasurable
      (Internal.TorusBox.measurable_boxToCylinder d d).aemeasurable]
    exact hcomp
  rw [Internal.TorusBox.map_boxToCylinder d d] at hU2map
  have hU2 : MemLp U 2 (cylinderMeasure d d) := by
    have hsm := hU2map.smul_measure
      (c := (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹) (by simp [hcne])
    rwa [smul_smul, ENNReal.inv_mul_cancel hcne hctop, one_smul] at hsm
  exact ⟨U, hU2.toLp U, hUc, hUu, hU2.coeFn_toLp⟩

/-! ## One `𝓕`-adapter Mathlib states only for the bundled `VectorFourier.fourierIntegral`

`fourier_congr_ae` is a one-line restatement of `VectorFourier.fourierIntegral_congr_ae` at
`𝓕 = Real.fourierIntegral`, where the `change` supplies the definitional unfolding that `rw`
cannot find.  Kept local to this file: it carries no Landau-damping content and no physical-layer
content either, so if a second consumer appears it belongs in `AnalysisBase` rather than here.

**Homogeneity of `𝓕` is deliberately not restated.**  `Limit.fourier_const_mul`
(`Limit/EquilibriumBridge/GaussianSchwartz.lean`) already is that fact in this very namespace, so
a copy here would be a same-namespace duplicate; the bridge below calls
`VectorFourier.fourierIntegral_const_smul` directly, which is what that lemma is. -/

/-- `𝓕` only sees the a.e.-class of its argument (it is an integral). -/
theorem fourier_congr_ae {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : f =ᵐ[volume] g) (w : EuclideanSpace ℝ (Fin d)) : 𝓕 f w = 𝓕 g w := by
  change VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin d))) f w
    = VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin d))) g w
  rw [VectorFourier.fourierIntegral_congr_ae _ _ _ h]

/-! ## The bridge -/

/-- **`MATH-R10-mixed-plancherel-bridge`.**  The physical analysis map *is* the base's mixed
Fourier coefficient, at the **dilated** frequency:

    ν_d · physCoeff u k (2π · η) = coeffFieldOf F k η ,

almost everywhere in `η` and exactly in `k`, where `ν_d = (2π)^{d/2}` is
`PeriodicSynthesis.fourierModeNormalization d` and `F` is any `CylinderL2 d d` element
represented by a function `U` that pulls back to `u`.

**Read the `2π` correctly.**  The two sides are not proportional as functions of a common
frequency: `Limit.velocityAnalysis` uses `e^{-i⟪ξ,v⟫}` and Mathlib's `𝓕` uses
`e^{-2πi⟪v,η⟫}`, so the relation is the frequency dilation `ξ = 2π η`
(`Limit.velocityAnalysis_eq_fourier`; `AnalysisBase`'s disclosed divergence A1).  Stating the
identity at `2π · η` is what keeps the almost-everywhere quantifier on the side where
`AnalysisBase` proves it, so that no null set has to be pushed through the dilation.

The three links are the landed `Limit.physCoeff_eq_velocityAnalysis_boxCoeff` (the Fubini swap),
`Limit.boxCoeff_eq_mFourierCoeff` (the position normalization across the `TorusBox` seam), and
`CylinderFourier.coeFn_Fcyl_slice_eq_fourierIntegral` (the base's iterated-integral description).

Regime: every `d`, every `k`; `u` integrable on `Q_d × ℝ^d`, with `U` a pointwise cylinder
representative of it and `F` an `L²` class containing `U`. -/
theorem physCoeff_dilate_ae_eq_coeffFieldOf {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {U : Cylinder d d → ℂ} {F : CylinderL2 d d}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hUu : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      U (Internal.TorusBox.boxToTorus x, v) = u x v)
    (hFU : (F : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] U)
    (k : LatticeVec d) :
    (fun eta : EuclideanSpace ℝ (Fin d) =>
        ((fourierModeNormalization d : ℝ) : ℂ) * physCoeff u k ((2 * Real.pi : ℝ) • eta))
      =ᵐ[volume] coeffFieldOf F k := by
  classical
  -- the slice-wise a.e. identification of `F` with `U`
  have hslice : ∀ᵐ v : EuclideanSpace ℝ (Fin d),
      (fun theta : UnitAddTorus (Fin d) => (F : Cylinder d d → ℂ) (theta, v))
        =ᵐ[torusMeasure d] fun theta : UnitAddTorus (Fin d) => U (theta, v) := by
    have hswap : ∀ᵐ z : EuclideanSpace ℝ (Fin d) × UnitAddTorus (Fin d)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (torusMeasure d)),
        (F : Cylinder d d → ℂ) z.swap = U z.swap :=
      (Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := torusMeasure d)
        ).quasiMeasurePreserving.ae hFU
    exact Measure.ae_ae_of_ae_prod hswap
  -- the box coefficient fibre, and its `mFourierCoeff` spelling
  have hbox : ∀ v : EuclideanSpace ℝ (Fin d),
      UnitAddTorus.mFourierCoeff (fun theta : UnitAddTorus (Fin d) => U (theta, v)) k
        = ((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff (fun x : X d => u x v) k := by
    intro v
    have h := boxCoeff_eq_mFourierCoeff (fun x : X d => u x v)
      (fun theta : UnitAddTorus (Fin d) => U (theta, v)) (fun x => hUu x v) k
    rw [h, ← mul_assoc, mul_inv_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]
  have hfk : ∀ᵐ v : EuclideanSpace ℝ (Fin d),
      UnitAddTorus.mFourierCoeff
          (fun theta : UnitAddTorus (Fin d) => (F : Cylinder d d → ℂ) (theta, v)) k
        = ((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff (fun x : X d => u x v) k := by
    filter_upwards [hslice] with v hv
    rw [mFourierCoeff_congr_ae hv k, hbox v]
  have hgint : Integrable (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := integrable_boxCoeff_fibre hu k
  have hint : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) =>
        UnitAddTorus.mFourierCoeff
          (fun theta : UnitAddTorus (Fin d) => (F : Cylinder d d → ℂ) (theta, v)) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((hgint.const_mul ((fourierModeNormalization d : ℝ) : ℂ)).congr
      (Filter.EventuallyEq.symm hfk))
  -- the base's iterated-integral description
  have hbase := coeFn_Fcyl_slice_eq_fourierIntegral d d F k hint
  -- the two `𝓕`s agree up to the normalization, at *every* frequency
  have hFourier : ∀ eta : EuclideanSpace ℝ (Fin d),
      (𝓕 fun v : EuclideanSpace ℝ (Fin d) =>
          UnitAddTorus.mFourierCoeff
            (fun theta : UnitAddTorus (Fin d) => (F : Cylinder d d → ℂ) (theta, v)) k) eta
        = ((fourierModeNormalization d : ℝ) : ℂ)
            * (𝓕 fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k) eta := by
    intro eta
    have hcongr : (𝓕 fun v : EuclideanSpace ℝ (Fin d) =>
          UnitAddTorus.mFourierCoeff
            (fun theta : UnitAddTorus (Fin d) => (F : Cylinder d d → ℂ) (theta, v)) k) eta
        = (𝓕 fun v : EuclideanSpace ℝ (Fin d) =>
            ((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff (fun x => u x v) k) eta := by
      exact fourier_congr_ae hfk eta
    rw [hcongr]
    have hsm : (fun v : EuclideanSpace ℝ (Fin d) =>
          ((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff (fun x => u x v) k)
        = ((fourierModeNormalization d : ℝ) : ℂ)
            • fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k := by
      funext v
      rfl
    rw [hsm]
    exact congrFun (VectorFourier.fourierIntegral_const_smul (E := ℂ) Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)
      ((fourierModeNormalization d : ℝ) : ℂ)) eta
  -- assemble
  filter_upwards [hbase] with eta heta
  have hphys : physCoeff u k ((2 * Real.pi : ℝ) • eta)
      = (𝓕 fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k) eta := by
    rw [physCoeff_eq_velocityAnalysis_boxCoeff hu k _, velocityAnalysis_eq_fourier, smul_smul]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hpi, one_smul]
  rw [hphys, ← hFourier eta, ← heta]
  rfl

/-! ## Continuity of the analysis map, and the dilation's Jacobian -/

/-- The `N = 0` case of `Limit.contDiff_physCoeff_of_integrable`: the analysis map of an
integrable function is continuous in the velocity frequency.  This is what makes the fibre
integrals below honest Lebesgue integrals of measurable functions. -/
theorem continuous_physCoeff_of_integrable {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) := by
  refine (contDiff_physCoeff_of_integrable (N := 0) hu (fun m hm => ?_) k).continuous
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (CylinderFourier.velocityBracket p.2 ^ (0 : ℕ) : ℝ) * ‖u p.1 p.2‖)
      = fun p : X d × EuclideanSpace ℝ (Fin d) => ‖u p.1 p.2‖ := by
    funext p
    rw [pow_zero, one_mul]
  rw [hfun]
  exact hu.norm

/-- **The dilation's Jacobian, in `ℝ≥0∞`.**  For `r > 0` on `ℝ^d`,

    ∫⁻ x, f (r · x) dx = (r^d)⁻¹ · ∫⁻ x, f x dx .

`MeasureTheory.Measure.map_addHaar_smul` plus `lintegral_map'`; no integrability hypothesis
beyond a.e.-measurability, because the integral is a lower Lebesgue one.

Regime: every `d`, every `r > 0`, every a.e.-measurable `f`. -/
theorem lintegral_comp_smul_euclidean {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : AEMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), f (r • x)
      = (ENNReal.ofReal (r ^ d))⁻¹ * ∫⁻ x : EuclideanSpace ℝ (Fin d), f x := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp
  have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin d) => r • x) volume
      = ENNReal.ofReal |(r ^ d)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hr.ne'
    rwa [hrank] at h
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) => r • x :=
    (measurable_const_smul r)
  have hfmap : AEMeasurable f
      (Measure.map (fun x : EuclideanSpace ℝ (Fin d) => r • x) volume) := by
    rw [hmap]
    exact hf.smul_measure _
  have hstep : ∫⁻ x : EuclideanSpace ℝ (Fin d), f (r • x)
      = ∫⁻ y : EuclideanSpace ℝ (Fin d), f y
          ∂(Measure.map (fun x : EuclideanSpace ℝ (Fin d) => r • x) volume) :=
    (lintegral_map' hfmap hmeas.aemeasurable).symm
  rw [hstep, hmap, lintegral_smul_measure]
  congr 1
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r ^ d)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity)]

/-! ## The mixed Plancherel identity for `Limit.physCoeff` -/

/-- The squared `L²` enorm of an `L²` class, as a lower Lebesgue integral. -/
theorem enorm_sq_eq_lintegral {α : Type*} [MeasurableSpace α] {mu : Measure α}
    (G : Lp ℂ 2 mu) : ‖G‖ₑ ^ 2 = ∫⁻ x, ‖(G : α → ℂ) x‖ₑ ^ 2 ∂mu := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable G)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast
    (((∫⁻ x, ‖(G : α → ℂ) x‖ₑ ^ (2 : ℝ) ∂mu)) ^ (1 / (2 : ℝ))) 2, ← ENNReal.rpow_mul]
  norm_num

/-- **The mixed Plancherel identity for the physical analysis map.**

    ∑ₖ ∫_ξ ‖physCoeff u k ξ‖² dξ = (2π)^d · ∫_{Q_d × ℝ^d} ‖u‖² .

The constant `(2π)^d` comes **entirely from the velocity leg**: `Limit.velocityAnalysis` is the
unnormalized transform `∫g(v)e^{-i⟪ξ,v⟫}dv`, whose Plancherel constant in this convention is
`(2π)^d`, while the position leg `Limit.boxCoeff` is an isometry onto `ℓ²` with constant `1`.
See the module docstring for the factor-by-factor account, including the `AnalysisBase`
mass-one-torus divergence that cancels internally.

Stated with `∫⁻ ‖·‖ₑ²` on both sides, so no finiteness enters the statement; the `L²` hypothesis
is only what produces the representative.

Regime: every `d`; `u` continuous, fibrewise `2π`-periodic in position, integrable and `L²` on
`Q_d × ℝ^d`. -/
theorem mixedCoeffSquare_physCoeff {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
    (hp : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hmem : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) 2
      (physProdMeasure d)) :
    mixedCoeffSquare (physCoeff u)
      = ENNReal.ofReal ((2 * Real.pi) ^ d)
          * ∫⁻ p : X d × EuclideanSpace ℝ (Fin d), ‖u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d) := by
  classical
  obtain ⟨U, F, hUc, hUu, hFU⟩ := exists_cylinderL2_rep hc hp hmem
  have hpipos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpowpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hne0 : ENNReal.ofReal ((2 * Real.pi) ^ d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpowpos).ne'
  have hnu : ((fourierModeNormalization d : ℝ)) ^ 2 = ((2 * Real.pi) ^ d)⁻¹ := by
    rw [fourierModeNormalization, div_pow, one_pow, Real.sq_sqrt hpowpos.le, one_div]
  have hnupos : (0 : ℝ) < fourierModeNormalization d := by
    rw [fourierModeNormalization]
    exact div_pos one_pos (Real.sqrt_pos.mpr hpowpos)
  -- the fibre identity
  have hfib : ∀ k : LatticeVec d,
      (∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖physCoeff u k xi‖ₑ ^ 2)
        = ENNReal.ofReal ((2 * Real.pi) ^ d) ^ 2
            * ∫⁻ eta : EuclideanSpace ℝ (Fin d), ‖coeffFieldOf F k eta‖ₑ ^ 2 := by
    intro k
    have hcontk : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) :=
      continuous_physCoeff_of_integrable hu k
    have haem : AEMeasurable (fun xi : EuclideanSpace ℝ (Fin d) => ‖physCoeff u k xi‖ₑ ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      ((hcontk.enorm).aemeasurable).pow_const 2
    have hdil := lintegral_comp_smul_euclidean (d := d) hpipos haem
    have hpt : ∀ᵐ eta : EuclideanSpace ℝ (Fin d),
        ‖physCoeff u k ((2 * Real.pi : ℝ) • eta)‖ₑ ^ 2
          = ENNReal.ofReal ((2 * Real.pi) ^ d) * ‖coeffFieldOf F k eta‖ₑ ^ 2 := by
      filter_upwards [physCoeff_dilate_ae_eq_coeffFieldOf hu hUu hFU k] with eta heta
      have hnorm : ‖coeffFieldOf F k eta‖ₑ
          = ENNReal.ofReal (fourierModeNormalization d)
              * ‖physCoeff u k ((2 * Real.pi : ℝ) • eta)‖ₑ := by
        rw [← heta, enorm_mul]
        congr 1
        rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hnupos.le]
      have hsq : (ENNReal.ofReal (fourierModeNormalization d)
            * ‖physCoeff u k ((2 * Real.pi : ℝ) • eta)‖ₑ) ^ 2
          = (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹
              * ‖physCoeff u k ((2 * Real.pi : ℝ) • eta)‖ₑ ^ 2 := by
        conv_lhs => rw [mul_pow]
        rw [← ENNReal.ofReal_pow hnupos.le, hnu, ENNReal.ofReal_inv_of_pos hpowpos]
      rw [hnorm, hsq, ← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
    calc (∫⁻ xi : EuclideanSpace ℝ (Fin d), ‖physCoeff u k xi‖ₑ ^ 2)
        = ENNReal.ofReal ((2 * Real.pi) ^ d)
            * ∫⁻ eta : EuclideanSpace ℝ (Fin d),
              ‖physCoeff u k ((2 * Real.pi : ℝ) • eta)‖ₑ ^ 2 := by
          rw [hdil, ← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal ((2 * Real.pi) ^ d)
            * ∫⁻ eta : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal ((2 * Real.pi) ^ d) * ‖coeffFieldOf F k eta‖ₑ ^ 2 := by
          rw [lintegral_congr_ae hpt]
      _ = ENNReal.ofReal ((2 * Real.pi) ^ d) ^ 2
            * ∫⁻ eta : EuclideanSpace ℝ (Fin d), ‖coeffFieldOf F k eta‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, sq]
  -- summing the fibres, and Parseval
  have hsum : mixedCoeffSquare (physCoeff u)
      = ENNReal.ofReal ((2 * Real.pi) ^ d) ^ 2 * mixedCoeffSquare (coeffFieldOf F) := by
    rw [mixedCoeffSquare_eq_tsum_lintegral, mixedCoeffSquare_eq_tsum_lintegral,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr hfib
  rw [hsum, parseval_mixed, enorm_sq_eq_lintegral]
  -- and back to the box
  have hUmeas : AEMeasurable (fun q : Cylinder d d => ‖U q‖ₑ ^ 2) (cylinderMeasure d d) :=
    ((hUc.enorm).aemeasurable).pow_const 2
  have hFae : (fun q : Cylinder d d => ‖(F : Cylinder d d → ℂ) q‖ₑ ^ 2)
      =ᵐ[cylinderMeasure d d] fun q : Cylinder d d => ‖U q‖ₑ ^ 2 := by
    filter_upwards [hFU] with q hq
    rw [hq]
  have hbox := Internal.TorusBox.lintegral_boxCylinder (d := d) (n := d) hUmeas
  have hpull : (∫⁻ q : X d × EuclideanSpace ℝ (Fin d),
        ‖U (Internal.TorusBox.boxToCylinder d d q)‖ₑ ^ 2
          ∂(Internal.TorusBox.boxCylinderMeasure d d))
      = ∫⁻ p : X d × EuclideanSpace ℝ (Fin d), ‖u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d) := by
    refine lintegral_congr fun q => ?_
    rw [show Internal.TorusBox.boxToCylinder d d q
        = (Internal.TorusBox.boxToTorus q.1, q.2) from rfl, hUu q.1 q.2]
  rw [hpull] at hbox
  rw [lintegral_congr_ae hFae, hbox, ← mul_assoc, ← sq]

end

end Limit

end LandauDamping
