import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.EuclideanVelocity
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Restriction
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Words

/-!
# The affine velocity shear  (`n = d`)

Blueprint items 25.38–25.45 — tex B **Thm 10** (affine shear of mixed coefficients, equal
dimensions) and tex B **Cor 5** (density of an affine shear).

## Equal dimensions by specialization (fork `F9-A`, weakening (l))

`t • v` has to be added to a *position* variable, so the shear `(S_t f)(x, v) := f(x - t v, v)`
only makes sense when the velocity and position dimensions agree.  Every declaration here therefore
takes a **single** dimension parameter `d` and lives on `Cylinder d d`; the type records the
restriction and no `n = d` hypothesis or type transport is needed.

## The `2π` normalization of the inclusion `ℝ^d → 𝕋^d`

`torusShift v` is `Internal.TorusBox.boxToTorus` applied to the coordinates of `v`, i.e. it divides
each coordinate by `2π` before projecting.  That is exactly the normalization which makes the mode
pullback come out as `e^{i k·v}` with **no** `2π` (`mFourier_torusShift`) — in source coordinates
`torusShift (t • v)` *is* `t v mod 2π`.  This is where blueprint items 4 and 5 finally get used
together, as `Plancherel/VelocityFactor.lean`'s docstring predicted.

## `srcCoeffIntegral`, not `srcCoeff`

tex B Thm 10 evaluates the coefficient at the **single point** `η + t k`, which is null, so
everything pointwise is stated against `srcCoeffIntegral` (item 24.11).  The `Lp`-based companion,
a.e. in `η`, is `affineShear_srcCoeff`.

## Deviations from the blueprint's literal signatures (disclosed, both strengthenings)

* `affineShear` (item 25.44) is proved **without** the blueprint's integrability hypothesis
  `hint`: the two source-normalized integrals have a.e.-equal integrands, so they agree whether or
  not the integrand is integrable (a Bochner integral of a non-integrable function is `0` on both
  sides).  `hint` survives only where it is genuinely needed, on the `Lp`-side companion
  `affineShear_srcCoeff`.
* `densityOfShear` (item 25.45) likewise needs only `Integrable F`, not a second hypothesis.

## Main declarations

* `torusShift` (25.38) with `mFourier_torusShift` — the `2π`-normalized inclusion `ℝ^d → 𝕋^d` and
  its mode pullback.
* `shearMap` (25.39) — tex B Thm 10's `(x, v) ↦ (x - t v, v)`, as a `MeasurableEquiv`;
  `measurePreserving_shearMap` (25.40) — the fact tex B uses silently.
* `shear` (25.41) — the shear as an `L²` **isometric equivalence** (stronger than the source,
  which never says `S_t` is an isometry), with `coeFn_shear`, `norm_shear`, `shear_zero`.
* `mFourierCoeff_comp_sub` (25.42) — a genuine Mathlib gap: `UnitAddTorus.mFourierCoeff` under
  translation.
* `mFourierCoeff_slice_shear`, `positionCoeff_shear` (25.43) — "the shear multiplies `f_k` by
  `e^{-i t k·v}`".
* **`affineShear` (25.44)** — tex B **Thm 10** — with `affineShear_srcCoeff`.
* **`densityOfShear` (25.45)** — tex B **Cor 5**.
-/

namespace CylinderFourier

open MeasureTheory Internal.TorusBox
open scoped ENNReal CylinderFourier

variable {d : ℕ}

/-! ## Translation invariance of the position measure -/

/-- The mass-1 position measure is right-invariant: it is a product of Haar measures on a
commutative group.  Needed for `measurePreserving_shearMap` and `mFourierCoeff_comp_sub`, and not
available by instance search on `torusMeasure` directly. -/
instance instIsAddRightInvariantTorusMeasure (d : ℕ) :
    (torusMeasure d).IsAddRightInvariant := by
  rw [torusMeasure]
  infer_instance

/-! ## Item 25.38 — the `2π`-normalized inclusion `ℝ^d → 𝕋^d` -/

/-- **Item 25.38.  The `2π`-normalized inclusion of velocity space into the position torus.**
`boxToTorus` divides by `2π`, which is exactly the normalization making the mode pullback
`e^{i k·v}` carry **no** `2π` (see `mFourier_torusShift`). -/
noncomputable def torusShift (v : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  Internal.TorusBox.boxToTorus (WithLp.ofLp v)

theorem measurable_torusShift : Measurable (torusShift (d := d)) :=
  measurable_boxToTorus.comp (Internal.EuclideanVelocity.coordToEuclidean d).symm.measurable

@[simp]
theorem torusShift_zero : torusShift (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  funext i
  change ((0 / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0
  simp

/-- **Item 25.38.  The mode pullback of the shift, with no `2π`.**

`e_k (torusShift v) = e^{i ⟪k, v⟫}`. -/
theorem mFourier_torusShift (k : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (torusShift v)
      = Complex.exp (Complex.I * ((inner ℝ (latticeToEuclidean k) v : ℝ) : ℂ)) := by
  rw [torusShift, mFourier_boxToTorus, real_inner_euclidean_eq_sum]
  norm_num

theorem latticeToEuclidean_neg (k : Fin d → ℤ) :
    latticeToEuclidean (-k) = -latticeToEuclidean (d := d) k := by
  refine PiLp.ext fun i => ?_
  simp

/-! ## Items 25.39–25.40 — the shear as a measure-preserving equivalence -/

/-- **Item 25.39.  Tex B Thm 10's affine shear** `(S_t f)(x, v) := f(x - t v, v)`, as the underlying
measurable equivalence of the cylinder. -/
noncomputable def shearMap (d : ℕ) (t : ℝ) : Cylinder d d ≃ᵐ Cylinder d d where
  toFun p := (p.1 - torusShift (t • p.2), p.2)
  invFun p := (p.1 + torusShift (t • p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun :=
    (measurable_fst.sub (measurable_torusShift.comp (measurable_snd.const_smul t))).prodMk
      measurable_snd
  measurable_invFun :=
    (measurable_fst.add (measurable_torusShift.comp (measurable_snd.const_smul t))).prodMk
      measurable_snd

@[simp]
theorem shearMap_apply (d : ℕ) (t : ℝ) (p : Cylinder d d) :
    shearMap d t p = (p.1 - torusShift (t • p.2), p.2) := rfl

@[simp]
theorem shearMap_symm_apply (d : ℕ) (t : ℝ) (p : Cylinder d d) :
    (shearMap d t).symm p = (p.1 + torusShift (t • p.2), p.2) := rfl

theorem shearMap_zero (d : ℕ) (p : Cylinder d d) : shearMap d 0 p = p := by
  simp

/-- **Item 25.40.**  The shear preserves the cylinder reference measure — the fact tex B Thm 10
uses silently ("periodicity in the `x`-variable").  Proved as a skew product over the velocity
factor, conjugated by the (measure-preserving) coordinate swap; the position leg is translation
invariant. -/
theorem measurePreserving_shearMap (d : ℕ) (t : ℝ) :
    MeasurePreserving (shearMap d t) (cylinderMeasure d d) (cylinderMeasure d d) := by
  have hswap1 : MeasurePreserving (Prod.swap : Cylinder d d → _) (cylinderMeasure d d)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (torusMeasure d)) := by
    rw [cylinderMeasure_eq_prod]
    exact Measure.measurePreserving_swap
  have hswap2 : MeasurePreserving
      (Prod.swap : EuclideanSpace ℝ (Fin d) × UnitAddTorus (Fin d) → _)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (torusMeasure d))
      (cylinderMeasure d d) := by
    rw [cylinderMeasure_eq_prod]
    exact Measure.measurePreserving_swap
  have hskew : MeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin d) × UnitAddTorus (Fin d) =>
        (q.1, q.2 - torusShift (t • q.1)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (torusMeasure d))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (torusMeasure d)) := by
    exact MeasurePreserving.skew_product
      (μa := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (μb := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (μc := torusMeasure d) (μd := torusMeasure d) (f := id)
      (g := fun (v : EuclideanSpace ℝ (Fin d)) (x : UnitAddTorus (Fin d)) =>
        x - torusShift (t • v))
      (MeasurePreserving.id _)
      (measurable_snd.sub (measurable_torusShift.comp (measurable_fst.const_smul t)))
      (Filter.Eventually.of_forall fun v =>
        (measurePreserving_sub_right (torusMeasure d) (torusShift (t • v))).map_eq)
  exact hswap2.comp (hskew.comp hswap1)

/-! ## Item 25.41 — the shear as an `L²` isometric equivalence -/

/-- The composition operator of the shear on `L²`, as a linear isometry. -/
noncomputable def shearₗᵢAux (d : ℕ) (t : ℝ) : CylinderL2 d d →ₗᵢ[ℂ] CylinderL2 d d :=
  Lp.compMeasurePreservingₗᵢ ℂ (shearMap d t) (measurePreserving_shearMap d t)

theorem coeFn_shearₗᵢAux (d : ℕ) (t : ℝ) (F : CylinderL2 d d) :
    (shearₗᵢAux d t F : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => (F : Cylinder d d → ℂ) (shearMap d t p) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_shearMap d t)

/-- The inverse composition operator (the shear by `-t`, in disguise). -/
noncomputable def shearₗᵢAuxSymm (d : ℕ) (t : ℝ) : CylinderL2 d d →ₗᵢ[ℂ] CylinderL2 d d :=
  Lp.compMeasurePreservingₗᵢ ℂ (shearMap d t).symm
    ((measurePreserving_shearMap d t).symm (shearMap d t))

theorem shearₗᵢAux_shearₗᵢAuxSymm (d : ℕ) (t : ℝ) (w : CylinderL2 d d) :
    shearₗᵢAux d t (shearₗᵢAuxSymm d t w) = w := by
  refine Lp.ext ?_
  have h2 : ((shearₗᵢAuxSymm d t w : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun q => (w : Cylinder d d → ℂ) ((shearMap d t).symm q) :=
    Lp.coeFn_compMeasurePreserving w ((measurePreserving_shearMap d t).symm (shearMap d t))
  have h3 := (measurePreserving_shearMap d t).quasiMeasurePreserving.ae_eq h2
  refine (coeFn_shearₗᵢAux d t (shearₗᵢAuxSymm d t w)).trans (h3.trans ?_)
  refine Filter.Eventually.of_forall fun p => ?_
  simp

theorem surjective_shearₗᵢAux (d : ℕ) (t : ℝ) : Function.Surjective (shearₗᵢAux d t) :=
  fun w => ⟨shearₗᵢAuxSymm d t w, shearₗᵢAux_shearₗᵢAuxSymm d t w⟩

/-- **Item 25.41.  The affine shear as an `L²` isometric equivalence.**

**Stronger than the source**, which never says `S_t` is an `L²` isometry: it is, and that is what
makes `S_t f ∈ L²` (which the source assumes silently) a theorem rather than a hypothesis. -/
noncomputable def shear (d : ℕ) (t : ℝ) : CylinderL2 d d ≃ₗᵢ[ℂ] CylinderL2 d d :=
  LinearIsometryEquiv.ofSurjective (shearₗᵢAux d t) (surjective_shearₗᵢAux d t)

theorem shear_apply (d : ℕ) (t : ℝ) (F : CylinderL2 d d) :
    shear d t F = shearₗᵢAux d t F := rfl

/-- **Item 25.41.  The working surface of `shear`.** -/
theorem coeFn_shear (d : ℕ) (t : ℝ) (F : CylinderL2 d d) :
    (shear d t F : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => (F : Cylinder d d → ℂ) (shearMap d t p) := by
  rw [shear_apply]
  exact coeFn_shearₗᵢAux d t F

theorem norm_shear (d : ℕ) (t : ℝ) (F : CylinderL2 d d) : ‖shear d t F‖ = ‖F‖ :=
  (shear d t).norm_map F

theorem shear_apply_zero (d : ℕ) (F : CylinderL2 d d) : shear d 0 F = F := by
  refine Lp.ext ((coeFn_shear d 0 F).trans (Filter.Eventually.of_forall fun p => ?_))
  simp only [shearMap_zero]

theorem shear_zero (d : ℕ) : shear d 0 = LinearIsometryEquiv.refl ℂ (CylinderL2 d d) :=
  LinearIsometryEquiv.ext (shear_apply_zero d)

/-! ## Item 25.42 — `mFourierCoeff` under translation (a Mathlib gap) -/

/-- The Fourier monomials are characters in the *point* variable.  Mathlib has `fourier_add`
(additivity in the index) but not this. -/
theorem fourier_apply_add {T : ℝ} {m : ℤ} (x y : AddCircle T) :
    AddCircle.fourier m (x + y) = AddCircle.fourier m x * AddCircle.fourier m y := by
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem mFourier_apply_add (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (x + y)
      = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  change (∏ i, fourier (k i) ((x + y) i)) = (∏ i, fourier (k i) (x i)) * ∏ i, fourier (k i) (y i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => fourier_apply_add (x i) (y i)

/-- **Item 25.42.  `UnitAddTorus.mFourierCoeff` under a translation** — a genuine Mathlib gap at
`v4.29.1`:

`\widehat{G(· - a)}(k) = e_{-k}(a) · \hat{G}(k)`. -/
theorem mFourierCoeff_comp_sub (G : UnitAddTorus (Fin d) → ℂ) (a : UnitAddTorus (Fin d))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => G (x - a)) k
      = UnitAddTorus.mFourier (-k) a * UnitAddTorus.mFourierCoeff G k := by
  have hsub := integral_sub_right_eq_self (μ := torusMeasure d)
    (fun y : UnitAddTorus (Fin d) => UnitAddTorus.mFourier (-k) (y + a) • G y) a
  rw [mFourierCoeff_eq_integral_torusMeasure, mFourierCoeff_eq_integral_torusMeasure]
  calc ∫ x, UnitAddTorus.mFourier (-k) x • G (x - a) ∂(torusMeasure d)
      = ∫ x, UnitAddTorus.mFourier (-k) (x - a + a) • G (x - a) ∂(torusMeasure d) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [sub_add_cancel]
    _ = ∫ x, UnitAddTorus.mFourier (-k) (x + a) • G x ∂(torusMeasure d) := hsub
    _ = ∫ x, UnitAddTorus.mFourier (-k) a • (UnitAddTorus.mFourier (-k) x • G x)
          ∂(torusMeasure d) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [mFourier_apply_add, smul_eq_mul]
        ring
    _ = UnitAddTorus.mFourier (-k) a
          * ∫ x, UnitAddTorus.mFourier (-k) x • G x ∂(torusMeasure d) := by
        rw [integral_smul, smul_eq_mul]

/-! ## Item 25.43 — the shear multiplies `f_k` by `e^{-i t k·v}` -/

/-- **Item 25.43, slice form.**  For almost every velocity `v`, the `k`-th position Fourier
coefficient of the sheared function is the original one times the phase `e^{-i t ⟪k, v⟫}`.  This is
the per-mode content of tex B Thm 10, and the workhorse of both `positionCoeff_shear` and
`affineShear`. -/
theorem mFourierCoeff_slice_shear (d : ℕ) (t : ℝ) (F : CylinderL2 d d) (k : Fin d → ℤ) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      UnitAddTorus.mFourierCoeff (fun x => (shear d t F : Cylinder d d → ℂ) (x, v)) k
        = Complex.exp (-(Complex.I * ((t * inner ℝ (latticeToEuclidean k) v : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff (fun x => (F : Cylinder d d → ℂ) (x, v)) k := by
  have hsl := ae_slice_of_ae_cylinderMeasure (coeFn_shear d t F)
  filter_upwards [hsl] with v hv
  have hco : UnitAddTorus.mFourierCoeff (fun x => (shear d t F : Cylinder d d → ℂ) (x, v)) k
      = UnitAddTorus.mFourierCoeff
          (fun x => (F : Cylinder d d → ℂ) (x - torusShift (t • v), v)) k :=
    mFourierCoeff_congr_ae hv k
  have hphase : UnitAddTorus.mFourier (-k) (torusShift (t • v))
      = Complex.exp (-(Complex.I * ((t * inner ℝ (latticeToEuclidean k) v : ℝ) : ℂ))) := by
    rw [mFourier_torusShift, latticeToEuclidean_neg, inner_neg_left, real_inner_smul_right]
    push_cast
    ring_nf
  rw [hco, mFourierCoeff_comp_sub (fun x => (F : Cylinder d d → ℂ) (x, v))
    (torusShift (t • v)) k, hphase]

/-- **Item 25.43.**  The per-mode content of tex B Thm 10, at the level of the position coefficient
operator: the shear multiplies `f_k` by `e^{-i t ⟪k, v⟫}`. -/
theorem positionCoeff_shear (d : ℕ) (t : ℝ) (F : CylinderL2 d d) (k : Fin d → ℤ) :
    (positionCoeff d d k (shear d t F) : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[volume] fun v =>
        Complex.exp (-(Complex.I * ((t * inner ℝ (latticeToEuclidean k) v : ℝ) : ℂ)))
          * (positionCoeff d d k F : EuclideanSpace ℝ (Fin d) → ℂ) v := by
  refine (coeFn_positionCoeff d d (shear d t F) k).trans ?_
  filter_upwards [mFourierCoeff_slice_shear d t F k, coeFn_positionCoeff d d F k] with v hv hvF
  rw [hv, hvF]

/-! ## Items 25.44–25.45 — tex B Thm 10 and Cor 5 -/

/-- **Item 25.44.  TEX B THM 10 — the affine shear of mixed coefficients.**

`\widehat{S_t f}(k, η) = f̂(k, η + t k)`.

**Exact**, including "There is no normalization factor" — none appears.  ⚠ Stated against
`srcCoeffIntegral` (item 24.11), not `srcCoeff` (item 24.10): the statement is *pointwise* in `η`
and `η + t k` is a null set for the `Lp` object.  The blueprint's integrability hypothesis is
dropped as unnecessary (module docstring); the `Lp`-side companion is `affineShear_srcCoeff`. -/
theorem affineShear (d : ℕ) (t : ℝ) (F : CylinderL2 d d) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (shear d t F) k η
      = srcCoeffIntegral d d F k (η + t • latticeToEuclidean k) := by
  rw [srcCoeffIntegral, srcCoeffIntegral]
  refine integral_congr_ae ?_
  filter_upwards [mFourierCoeff_slice_shear d t F k] with v hv
  rw [hv]
  have hinner : (inner ℝ v (η + t • latticeToEuclidean k) : ℝ)
      = (inner ℝ v η : ℝ) + t * (inner ℝ (latticeToEuclidean k) v : ℝ) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm v (latticeToEuclidean k)]
  rw [hinner]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **Item 25.44, `Lp` companion.**  The a.e.-in-`η` form, for callers that want the `Lp`-based
`srcCoeff` on the left. -/
theorem affineShear_srcCoeff (d : ℕ) (t : ℝ) (F : CylinderL2 d d) (k : Fin d → ℤ)
    (hint : Integrable
      (fun v => UnitAddTorus.mFourierCoeff
        (fun x => (shear d t F : Cylinder d d → ℂ) (x, v)) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (fun η => srcCoeff d d (shear d t F) (k, η)) =ᵐ[volume]
      fun η => srcCoeffIntegral d d F k (η + t • latticeToEuclidean k) :=
  (coeFn_srcCoeff_eq_srcCoeffIntegral d d (shear d t F) k hint).trans
    (Filter.Eventually.of_forall fun η => affineShear d t F k η)

/-- **Item 25.45.  TEX B COR 5 — the density of an affine shear.**

`\widehat{ρ_{S_t f}}(k) = f̂(k, t k)`.

"Again there is no extra `(2π)^d` factor" — none appears. -/
theorem densityOfShear (d : ℕ) (t : ℝ) (F : CylinderL2 d d)
    (hF : Integrable (F : Cylinder d d → ℂ) (cylinderMeasure d d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (velocityDensity d d (shear d t F)) k
      = srcCoeffIntegral d d F k (t • latticeToEuclidean k) := by
  have hcomp : Integrable
      (fun p : Cylinder d d => (F : Cylinder d d → ℂ) (shearMap d t p)) (cylinderMeasure d d) :=
    ((measurePreserving_shearMap d t).integrable_comp_emb
      (shearMap d t).measurableEmbedding).mpr hF
  have hFs : Integrable ((shear d t F : CylinderL2 d d) : Cylinder d d → ℂ)
      (cylinderMeasure d d) := hcomp.congr (coeFn_shear d t F).symm
  rw [etaZeroRestriction d d (shear d t F) hFs k, affineShear d t F k 0, zero_add]

end CylinderFourier
