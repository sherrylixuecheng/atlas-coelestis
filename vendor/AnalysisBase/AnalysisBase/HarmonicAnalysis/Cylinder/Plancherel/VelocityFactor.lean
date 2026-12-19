import AnalysisBase.HarmonicAnalysis.Cylinder.MixedL2
import AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2

/-!
# The velocity (Euclidean) factor of the cylinder Plancherel isometry

Layer 3, blueprint item 12: the **velocity half** of the mixed cylinder Fourier transform, on
`EuclideanSpace ℝ (Fin n)` with Lebesgue measure and **no position variable present**.  The
position factor is `AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.TorusFactor`; the two are
combined in `...Plancherel.TensorAssembly`.

Because the canonical cylinder puts velocity on `EuclideanSpace ℝ (Fin n)` (blueprint item 1),
this factor *is* Mathlib's unitary `L²`-Plancherel operator `MeasureTheory.Lp.fourierTransformₗᵢ`
verbatim: `velocityFtₗᵢ n` is a definitional wrapper with **constant `1`**, no measure rescaling
and no `(2π)` factor.  This is the whole point of the choice of ambient velocity space.

## Phase convention: a dilation, not a scalar, versus the source `.tex` (audit finding A1)

The source `.tex`'s velocity transform is *unnormalized*, `f̂(k,η) = ∫ f_k(v) e^{-i v·η} dv`;
Mathlib's `𝓕` (hence `velocityFtₗᵢ`) uses `e^{-2πi⟪v,η⟫}`, for which Lebesgue measure is
self-dual.  These are **not** related by a scalar constant: they differ by a *dilation of the
frequency variable*, `f̂_tex(k, η) = 𝓕 f_k (η / 2π)`.  Consequently blueprint item 24 (relating
the unitary `Fcyl` coefficients to the source-normalized ones) cannot be a pointwise scalar
identity in the velocity leg; it must include this frequency change-of-variables.  The
composite is still exactly the source's `(2π)^{n-d}`: the frequency dilation contributes
`(2π)^n`, the position bridge (`Internal.TorusBox`) contributes `(2π)^{-d}`.  Nothing in *this*
module is wrong — `velocityFtₗᵢ` is honestly Mathlib's unitary transform, self-dual for its own
convention — but no downstream item should assume the tex and Mathlib velocity coefficients
agree up to a bare constant.

## Main declarations

* `velocityFtₗᵢ n : Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 volume` on `EuclideanSpace ℝ (Fin n)` — the
  working definition, with `velocityFtₗᵢ_eq_fourierTransformₗᵢ` and `velocityFtₗᵢ_apply`.
* `velocityFtₗᵢ_toLp_schwartz` — the defining equation on Schwartz representatives:
  the transform of `f.toLp 2` is `(𝓕 f).toLp 2`.
* `velocityFtₗᵢ_coeFn_ae_eq_fourierIntegral` — on `L¹ ∩ L²` representatives the transform is
  a.e. the *pointwise integral* transform `𝓕 h`.  (Mathlib has no such identification; it comes
  from `AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2`.)
* `norm_velocityFtₗᵢ` — Plancherel with constant `1`.
* `zeroCylinderₗᵢ n : CylinderL2 0 n ≃ₗᵢ[ℂ] Lp ℂ 2 volume` — the `d = 0` marginal collapse of
  the cylinder (the position factor is a one-point probability space), with the a.e. equation
  `zeroCylinderₗᵢ_coeFn` and the inverse `zeroCylinderₗᵢ_symm_coeFn`.
* `velocityFtCylinderₗᵢ n : CylinderL2 0 n ≃ₗᵢ[ℂ] Lp ℂ 2 volume` — the **blueprint-literal
  item-12 signature**, namely the collapse followed by `velocityFtₗᵢ`.

## Disclosed divergences from blueprint item 12

1. **Shape.**  The blueprint states item 12 on the `d = 0` cylinder slice,
   `CylinderL2 0 n ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))`.  The tensor
   assembly (item 13) needs a transform of the *velocity factor measure alone*, so the working
   definition here is the direct form `Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 volume`.  The blueprint's
   `d = 0` shape is supplied in full as `velocityFtCylinderₗᵢ`, via the marginal collapse
   `zeroCylinderₗᵢ`; nothing is missing, but item 13 uses `velocityFtₗᵢ`, not
   `velocityFtCylinderₗᵢ`.
2. **Item 5 unused.**  The blueprint routes item 12 "through item 5"
   (`CylinderFourier.Internal.EuclideanVelocity.coordToEuclidean`, the measure-preserving
   identification `(Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n)`).  With velocity already living on
   `EuclideanSpace ℝ (Fin n)`, no such transport is needed and item 5 is **not** used here.  It
   remains available for the source-normalized coordinate statements downstream (blueprint
   items 24–25), which is where the coordinate view actually appears.
-/

namespace CylinderFourier.Plancherel.VelocityFactor

open MeasureTheory
open scoped FourierTransform SchwartzMap CylinderFourier

-- `open scoped CylinderFourier` above recovers Mathlib's mass-1 `MeasureSpace UnitAddCircle`
-- instance (and the `IsProbabilityMeasure` fact) from the single `scoped instance` declared in
-- `AnalysisBase.HarmonicAnalysis.Cylinder.Type`.  Needed for the `d = 0` cylinder slice below:
-- without it, `SigmaFinite (cylinderMeasure 0 n)` does not synthesize.

/-! ## Item 12 — the velocity Fourier transform -/

/-- **Item 12 (working shape).**  The velocity Fourier–Plancherel transform on
`L²(EuclideanSpace ℝ (Fin n))`: Mathlib's unitary `L²` Fourier transform, unchanged.  Isometric
with constant `1`; no measure rescaling and no `(2π)` factor. -/
noncomputable def velocityFtₗᵢ (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ

/-- `velocityFtₗᵢ` *is* Mathlib's `L²`-Plancherel operator; the wrapper adds nothing. -/
theorem velocityFtₗᵢ_eq_fourierTransformₗᵢ (n : ℕ) :
    velocityFtₗᵢ n = Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ := rfl

/-- `velocityFtₗᵢ` agrees with the `𝓕` notation for the `L²` Fourier transform. -/
theorem velocityFtₗᵢ_apply (n : ℕ) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    velocityFtₗᵢ n g = 𝓕 g := rfl

/-- **Defining equation on Schwartz representatives.**  On the dense subspace of Schwartz
functions the velocity transform is the Schwartz Fourier transform.  This is the equation that
determines `velocityFtₗᵢ` (Mathlib builds it by density extension from exactly this). -/
theorem velocityFtₗᵢ_toLp_schwartz (n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    velocityFtₗᵢ n (f.toLp 2) = (𝓕 f).toLp 2 :=
  SchwartzMap.toLp_fourier_eq f

/-- **Pointwise form on `L¹ ∩ L²` representatives.**  For `h` both integrable and square
integrable, the velocity transform of `h` is almost everywhere the *integral* Fourier transform
`𝓕 h = ∫ v, exp(-2πi⟪v, ·⟫) • h v` — with no normalizing constant, since Mathlib's `𝓕` uses the
`exp(-2πi⟪·,·⟫)` convention for which Lebesgue measure is already self-dual. -/
theorem velocityFtₗᵢ_coeFn_ae_eq_fourierIntegral (n : ℕ)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hint : Integrable h) (hL2 : MemLp h 2) :
    (velocityFtₗᵢ n (hL2.toLp h) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕 h :=
  FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hint hL2

/-- **Velocity Plancherel with constant `1`.** -/
theorem norm_velocityFtₗᵢ (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖velocityFtₗᵢ n g‖ = ‖g‖ :=
  (velocityFtₗᵢ n).norm_map g

/-! ## The `d = 0` cylinder slice (blueprint-literal item-12 shape)

For `d = 0` the position factor `UnitAddTorus (Fin 0)` is a one-point space carrying the mass-1
Dirac measure, so `cylinderMeasure 0 n` is the pushforward of `volume` along `v ↦ (⋆, v)` and
`CylinderL2 0 n` is isometric to `L²(EuclideanSpace ℝ (Fin n))`.  Both directions are
composition with a measure-preserving map, so no constant appears.
-/

variable {n : ℕ}

/-- The `d = 0` cylinder is measurably the velocity space: the position factor is a one-point
space. -/
def zeroCylinderMeasurableEquiv (n : ℕ) :
    Cylinder 0 n ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun := Prod.snd
  invFun := fun v => (default, v)
  left_inv := fun _ => Prod.ext_iff.mpr ⟨Subsingleton.elim _ _, rfl⟩
  right_inv := fun _ => rfl
  measurable_toFun := measurable_snd
  measurable_invFun := measurable_const.prodMk measurable_id

@[simp]
theorem zeroCylinderMeasurableEquiv_apply (p : Cylinder 0 n) :
    zeroCylinderMeasurableEquiv n p = p.2 := rfl

@[simp]
theorem zeroCylinderMeasurableEquiv_symm_apply (v : EuclideanSpace ℝ (Fin n)) :
    (zeroCylinderMeasurableEquiv n).symm v = (default, v) := rfl

/-- **The `d = 0` marginal collapse, at the level of measures.**  Projecting off a probability
factor is measure preserving; the mass-1 (`F0-native`) normalization of the torus factor is
exactly what makes the constant `1` here. -/
theorem measurePreserving_zeroCylinderMeasurableEquiv (n : ℕ) :
    MeasurePreserving (zeroCylinderMeasurableEquiv n) (cylinderMeasure 0 n)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨(zeroCylinderMeasurableEquiv n).measurable, ?_⟩
  change Measure.map Prod.snd (cylinderMeasure 0 n) = volume
  rw [cylinderMeasure_eq_prod, Measure.map_snd_prod, torusMeasure_univ, one_smul]

theorem measurePreserving_zeroCylinderMeasurableEquiv_symm (n : ℕ) :
    MeasurePreserving (zeroCylinderMeasurableEquiv n).symm
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (cylinderMeasure 0 n) :=
  (measurePreserving_zeroCylinderMeasurableEquiv n).symm (zeroCylinderMeasurableEquiv n)

/-- The forward collapse `CylinderL2 0 n →ₗᵢ L²(EuclideanSpace ℝ (Fin n))`: restrict to the
velocity fibre over the unique position point. -/
noncomputable def zeroCylinderₗᵢAux (n : ℕ) :
    CylinderL2 0 n →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compMeasurePreservingₗᵢ ℂ (zeroCylinderMeasurableEquiv n).symm
    (measurePreserving_zeroCylinderMeasurableEquiv_symm n)

/-- The constant extension in the (unique) position variable, a right inverse of
`zeroCylinderₗᵢAux`. -/
noncomputable def zeroCylinderExtend (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →+ CylinderL2 0 n :=
  Lp.compMeasurePreserving (zeroCylinderMeasurableEquiv n)
    (measurePreserving_zeroCylinderMeasurableEquiv n)

/-- Restricting the constant extension recovers the original velocity function. -/
theorem zeroCylinderₗᵢAux_zeroCylinderExtend (n : ℕ)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    zeroCylinderₗᵢAux n (zeroCylinderExtend n w) = w := by
  -- `Prod.snd ∘ (fun v => (default, v))` is *definitionally* the identity, so the generic
  -- composition law for `compMeasurePreserving` collapses to `compMeasurePreserving_id_apply`.
  refine Eq.trans ?_ (Lp.compMeasurePreserving_id_apply (E := ℂ) (p := 2) w)
  exact (Lp.compMeasurePreserving_comp_apply (E := ℂ) (p := 2) w
    (measurePreserving_zeroCylinderMeasurableEquiv n)
    (measurePreserving_zeroCylinderMeasurableEquiv_symm n)).symm

theorem surjective_zeroCylinderₗᵢAux (n : ℕ) : Function.Surjective (zeroCylinderₗᵢAux n) :=
  fun w => ⟨zeroCylinderExtend n w, zeroCylinderₗᵢAux_zeroCylinderExtend n w⟩

/-- **The `d = 0` marginal collapse.**  `CylinderL2 0 n ≃ₗᵢ[ℂ] L²(EuclideanSpace ℝ (Fin n))`:
integrating out a one-point probability factor is an isometric isomorphism, constant `1`. -/
noncomputable def zeroCylinderₗᵢ (n : ℕ) :
    CylinderL2 0 n ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearIsometryEquiv.ofSurjective (zeroCylinderₗᵢAux n) (surjective_zeroCylinderₗᵢAux n)

theorem zeroCylinderₗᵢ_apply (n : ℕ) (F : CylinderL2 0 n) :
    zeroCylinderₗᵢ n F = zeroCylinderₗᵢAux n F := rfl

/-- The collapse is restriction to the velocity fibre over the unique position point. -/
theorem zeroCylinderₗᵢ_coeFn (n : ℕ) (F : CylinderL2 0 n) :
    (zeroCylinderₗᵢ n F : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] fun v => (F : Cylinder 0 n → ℂ) (default, v) := by
  rw [zeroCylinderₗᵢ_apply]
  exact Lp.coeFn_compMeasurePreserving F (measurePreserving_zeroCylinderMeasurableEquiv_symm n)

/-- The inverse collapse is the constant extension in the (unique) position variable. -/
theorem zeroCylinderₗᵢ_symm_apply (n : ℕ)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (zeroCylinderₗᵢ n).symm w = zeroCylinderExtend n w := by
  refine (zeroCylinderₗᵢ n).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, zeroCylinderₗᵢ_apply]
  exact (zeroCylinderₗᵢAux_zeroCylinderExtend n w).symm

theorem zeroCylinderₗᵢ_symm_coeFn (n : ℕ)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (((zeroCylinderₗᵢ n).symm w : CylinderL2 0 n) : Cylinder 0 n → ℂ)
      =ᵐ[cylinderMeasure 0 n] fun p => (w : EuclideanSpace ℝ (Fin n) → ℂ) p.2 := by
  rw [zeroCylinderₗᵢ_symm_apply]
  exact Lp.coeFn_compMeasurePreserving w (measurePreserving_zeroCylinderMeasurableEquiv n)

/-- **Item 12 (blueprint-literal shape).**  The velocity Plancherel isometry stated on the
`d = 0` cylinder slice, exactly as the blueprint asks: the marginal collapse followed by the
velocity Fourier transform.  Constant `1`. -/
noncomputable def velocityFtCylinderₗᵢ (n : ℕ) :
    CylinderL2 0 n ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (zeroCylinderₗᵢ n).trans (velocityFtₗᵢ n)

theorem velocityFtCylinderₗᵢ_eq_trans (n : ℕ) :
    velocityFtCylinderₗᵢ n = (zeroCylinderₗᵢ n).trans (velocityFtₗᵢ n) := rfl

theorem velocityFtCylinderₗᵢ_apply (n : ℕ) (F : CylinderL2 0 n) :
    velocityFtCylinderₗᵢ n F = velocityFtₗᵢ n (zeroCylinderₗᵢ n F) := rfl

theorem norm_velocityFtCylinderₗᵢ (n : ℕ) (F : CylinderL2 0 n) :
    ‖velocityFtCylinderₗᵢ n F‖ = ‖F‖ :=
  (velocityFtCylinderₗᵢ n).norm_map F

end CylinderFourier.Plancherel.VelocityFactor
