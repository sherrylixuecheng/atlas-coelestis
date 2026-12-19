import LandauDamping.Physical.Field
import LandauDamping.Physical.CoeffMultiplier
import LandauDamping.Physical.VelocityIntegral
import LandauDamping.Limit.CauchyRepair.Shear

/-!
# The shear product, on the analysis side

`Limit.shearDot t E u` is the coefficient-space form of the product `Φ·u`, where `Φ` is the free
transport pullback `(z,v) ↦ Φ(z + t·v)` of a torus field with lattice coefficients `E`:

    (shearDot t E u)(k, η) = ∑_l ∑_j E(l)_j · u_j(k − l, η − t·l) .

The synthesis direction of that identity is landed (`Limit.profileReconstruction_shearDot`), but
it hypothesises mixed **Gevrey** decay and a finite-Sobolev competitor has none, so the analysis
direction has to be proved from scratch under polynomial hypotheses.  That is this module: the
mode shift `(k, η) ↦ (k − l, η − t·l)` is exactly what the character
`latticeChar l (z + t·v) = latticeChar l z · e^{i t⟪l,v⟫}` does to `Limit.physCoeff`'s two
integrands, and nothing else is involved.

## Contents

* `Limit.mixedChar` — the joint analysis character `e^{-i⟪k,z⟫}e^{-i⟪η,v⟫}` of `Limit.physCoeff`,
  and `Limit.physCoeff_eq_prodIntegral`, which presents `physCoeff` as a **single** integral
  against it on `Limit.physProdMeasure d`.  Every interchange below is then one application of a
  Fubini or a dominated-convergence lemma rather than two nested ones.
* `Limit.latticeChar_add_smul` — the character factorization along the characteristic line.
* `Limit.physCoeff_latticeCharShear` — **the modulation identity**, and it carries no hypothesis
  at all: both steps are pointwise rewritings of an integrand plus `integral_const_mul`, so it
  holds at the Bochner integral's junk value too.
* `Limit.physCoeff_tsum_latticeCharShear_mul` — the same for an `ℓ¹` superposition of modes, which
  is where the one genuine interchange (`integral_tsum_of_summable_integral_norm`) is spent.
* `Limit.physCoeff_physicalField_mul` and `Limit.physCoeff_physicalField_shearDot` — the two forms
  the competitor's equation consumes: the field `Limit.physicalField W b t` evaluated on the
  characteristic, against one factor and against a `Fin d`-indexed family.  The second **is**
  `Limit.shearDot`.

## Regime

Every `d`, every `t : ℝ` (no sign condition), every mode `k` and velocity frequency `η`.  The
superposition lemmas ask absolute summability of the mode coefficients and joint integrability of
the profile on `Q_d × ℝ^d`; the modulation identity asks nothing.  No decay, smallness, Gevrey or
`ε`-uniformity hypothesis appears anywhere in the file.

## Fidelity

Helpers throughout; no source `label:`.  These are the mode-bookkeeping half of blueprint items
19.26–19.28 of `_formalization/r10_physical_uniqueness.blueprint.md`, separated from the
integration-by-parts half so that neither proof carries the other's hypotheses.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The joint analysis character -/

/-- **The joint analysis character** `e^{-i⟪k,z⟫}·e^{-i⟪η,v⟫}` that `Limit.physCoeff` integrates
against, as one function on `Q_d × ℝ^d`.

Regime: every `d`, `k`, `η`, `p`; unimodular everywhere. -/
def mixedChar (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (p : X d × EuclideanSpace ℝ (Fin d)) : ℂ :=
  boxChar k p.1 * Complex.exp (-(Complex.I * ((⟪eta, p.2⟫ : ℝ) : ℂ)))

theorem mixedChar_def (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    mixedChar k eta p
      = boxChar k p.1 * Complex.exp (-(Complex.I * ((⟪eta, p.2⟫ : ℝ) : ℂ))) := rfl

@[simp] theorem norm_mixedChar (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (p : X d × EuclideanSpace ℝ (Fin d)) : ‖mixedChar k eta p‖ = 1 := by
  rw [mixedChar_def, norm_mul, norm_boxChar, norm_exp_neg_I_mul_ofReal, mul_one]

theorem continuous_mixedChar (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous (mixedChar (d := d) k eta) :=
  ((continuous_boxChar k).comp continuous_fst).mul
    ((continuous_velocityChar eta).comp continuous_snd)

/-- Multiplying an integrable joint profile by the unimodular character keeps it integrable. -/
theorem integrable_mul_mixedChar {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2 * mixedChar k eta p)
      (physProdMeasure d) :=
  hu.mul_bdd (c := 1) (continuous_mixedChar k eta).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => le_of_eq (norm_mixedChar k eta p))

/-! ## The product-integral representation -/

/-- **`Limit.physCoeff` as a single integral on `Q_d × ℝ^d`.**

    physCoeff u k η = (2π)^{-d/2} · ∫_{Q_d × ℝ^d} u(z,v) · e^{-i⟪k,z⟫} e^{-i⟪η,v⟫} d(z,v) .

The constant is `Limit.boxCoeffConst d = ν_d⁻¹(2π)^{-d}`, which is again `(2π)^{-d/2}`
(`boxCoeffConst_eq_fourierModeNormalization`).  This is Fubini and nothing else; the hypothesis is
joint integrability, which is what the physical class supplies
(`Limit.integrable_physMoment_of_memPhysHkEll`).

Regime: every `d`, `k`, `η`; `u` jointly integrable. -/
theorem physCoeff_eq_prodIntegral {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff u k eta
      = ((boxCoeffConst d : ℝ) : ℂ)
        * ∫ p, u p.1 p.2 * mixedChar k eta p ∂(physProdMeasure d) := by
  have hint := integrable_mul_mixedChar hu k eta
  have hfib : ∀ x : X d,
      velocityAnalysis (u x) eta * boxChar k x
        = ∫ v : EuclideanSpace ℝ (Fin d), u x v * mixedChar k eta (x, v) := by
    intro x
    have h1 : (∫ v : EuclideanSpace ℝ (Fin d), u x v * mixedChar k eta (x, v))
        = ∫ v : EuclideanSpace ℝ (Fin d),
            (u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))) * boxChar k x :=
      integral_congr_ae (Filter.Eventually.of_forall fun v => by
        simp only [mixedChar_def]
        ring)
    have h2 : (∫ v : EuclideanSpace ℝ (Fin d),
          (u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))) * boxChar k x)
        = (∫ v : EuclideanSpace ℝ (Fin d),
            u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))) * boxChar k x :=
      MeasureTheory.integral_mul_const (boxChar k x)
        (fun v : EuclideanSpace ℝ (Fin d) =>
          u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))))
    rw [h1, h2, velocityAnalysis_def]
  have hfubini : (∫ x, (∫ v : EuclideanSpace ℝ (Fin d), u x v * mixedChar k eta (x, v))
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = ∫ p, u p.1 p.2 * mixedChar k eta p ∂(physProdMeasure d) :=
    integral_integral hint
  have hstep : (∫ x, velocityAnalysis (u x) eta * boxChar k x
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = ∫ p, u p.1 p.2 * mixedChar k eta p ∂(physProdMeasure d) := by
    rw [← hfubini]
    exact integral_congr_ae (Filter.Eventually.of_forall hfib)
  have hcast : ((boxCoeffConst d : ℝ) : ℂ)
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ := by
    rw [boxCoeffConst]
    push_cast
    ring
  rw [physCoeff_apply, boxCoeff_eq_boxMeasure_integral, hstep, hcast]

/-! ## The character on the characteristic line -/

/-- **The character factorization along the characteristic line.**

    latticeChar l (z + t·v) = latticeChar l z · e^{i⟪t·l, v⟫} .

`Limit.boxChar_sub_smul` with the frequency conjugated; the character algebra is not redone. -/
theorem latticeChar_add_smul (t : ℝ) (l : LatticeVec d) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    latticeChar l (z + t • euclideanToX v)
      = latticeChar l z
        * Complex.exp (Complex.I *
            ((⟪t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)) := by
  have hcancel : z + t • euclideanToX v - t • euclideanToX v = z := by abel
  have hb := boxChar_sub_smul t l (z + t • euclideanToX v) v
  rw [hcancel] at hb
  have hlc : ∀ x : X d, latticeChar l x = (boxChar l x)⁻¹ := by
    intro x
    rw [boxChar_def, latticeChar_def, mixedIntRealDot_def, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hinv : (Complex.exp (-(Complex.I *
      ((⟪t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))))⁻¹
      = Complex.exp (Complex.I *
          ((⟪t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)) := by
    rw [← Complex.exp_neg, neg_neg]
  rw [hlc, hlc, hb, mul_inv, hinv]
  ring

/-- The sheared character is continuous on the product. -/
theorem continuous_latticeCharShear (t : ℝ) (l : LatticeVec d) :
    Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
      latticeChar l (p.1 + t • euclideanToX p.2) := by
  have hetx : Continuous (euclideanToX : EuclideanSpace ℝ (Fin d) → X d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous
  have hconst : Continuous (fun _ : X d × EuclideanSpace ℝ (Fin d) => t) := continuous_const
  have hshift : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      t • euclideanToX p.2) := hconst.smul (hetx.comp continuous_snd)
  exact (continuous_latticeChar l).comp (continuous_fst.add hshift)

/-- The sheared character preserves joint integrability. -/
theorem integrable_latticeCharShear_mul (t : ℝ) (l : LatticeVec d)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d)) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        latticeChar l (p.1 + t • euclideanToX p.2) * u p.1 p.2) (physProdMeasure d) :=
  hu.bdd_mul (c := 1) (continuous_latticeCharShear t l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => le_of_eq (norm_latticeChar l _))

/-! ## The modulation identity -/

/-- **The modulation identity, and it is unconditional.**

    physCoeff (fun z v => latticeChar l (z + t·v) · u z v) k η
      = physCoeff u (k − l) (η − t·l) .

Both steps are pointwise rewritings of an integrand followed by `integral_const_mul`, so no
integrability enters and the identity holds at the junk value as well.

Regime: every `d`, `t`, `l`, `u`, `k`, `η`. -/
theorem physCoeff_latticeCharShear (t : ℝ) (l : LatticeVec d)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun z v => latticeChar l (z + t • euclideanToX v) * u z v) k eta
      = physCoeff u (k - l) (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := by
  have hvel : ∀ x : X d,
      velocityAnalysis (fun v => latticeChar l (x + t • euclideanToX v) * u x v) eta
        = latticeChar l x
          * velocityAnalysis (u x)
              (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := by
    intro x
    have h1 : (∫ v : EuclideanSpace ℝ (Fin d),
          latticeChar l (x + t • euclideanToX v) * u x v
            * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))))
        = ∫ v : EuclideanSpace ℝ (Fin d), latticeChar l x *
            (u x v * Complex.exp (-(Complex.I *
              ((⟪eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      have hinner : (⟪eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ)
          = (⟪eta, v⟫ : ℝ)
            - (⟪t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) :=
        inner_sub_left _ _ _
      have hsplit : Complex.exp (-(Complex.I *
            ((⟪eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
          = Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))
            * Complex.exp (Complex.I *
                ((⟪t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)) := by
        rw [hinner, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsplit, latticeChar_add_smul]
      ring
    have h2 : (∫ v : EuclideanSpace ℝ (Fin d), latticeChar l x *
          (u x v * Complex.exp (-(Complex.I *
            ((⟪eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))))
        = latticeChar l x * ∫ v : EuclideanSpace ℝ (Fin d),
            u x v * Complex.exp (-(Complex.I *
              ((⟪eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))) :=
      MeasureTheory.integral_const_mul (latticeChar l x)
        (fun v : EuclideanSpace ℝ (Fin d) =>
          u x v * Complex.exp (-(Complex.I *
            ((⟪eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))))
    rw [velocityAnalysis_def, h1, h2, velocityAnalysis_def]
  have hpos : ∀ w : X d → ℂ,
      boxCoeff (fun x => latticeChar l x * w x) k = boxCoeff w (k - l) := by
    intro w
    rw [boxCoeff_eq_boxMeasure_integral, boxCoeff_eq_boxMeasure_integral]
    apply congrArg (fun z : ℂ =>
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * z)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hchar : latticeChar l x * boxChar k x = boxChar (k - l) x := by
      have h1 : boxChar k x = latticeChar (-k) x := (latticeChar_neg_eq k x).symm
      have h2 : boxChar (k - l) x = latticeChar (-(k - l)) x := (latticeChar_neg_eq (k - l) x).symm
      rw [h1, h2, ← latticeChar_add]
      apply congrArg (fun mode : LatticeVec d => latticeChar mode x)
      abel
    calc latticeChar l x * w x * boxChar k x
        = w x * (latticeChar l x * boxChar k x) := by ring
      _ = w x * boxChar (k - l) x := by rw [hchar]
  have hfun : (fun x : X d =>
        velocityAnalysis (fun v => latticeChar l (x + t • euclideanToX v) * u x v) eta)
      = fun x : X d => latticeChar l x
          * velocityAnalysis (u x)
              (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := funext hvel
  rw [physCoeff_apply, physCoeff_apply, hfun, hpos]

/-! ## The superposition -/

/-- An `ℓ¹` superposition of sheared characters is continuous. -/
theorem continuous_tsum_latticeCharShear (t : ℝ) {c : LatticeVec d → ℂ}
    (hc : Summable fun l : LatticeVec d => ‖c l‖) :
    Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∑' l : LatticeVec d, c l * latticeChar l (p.1 + t • euclideanToX p.2) :=
  continuous_tsum (fun l => continuous_const.mul (continuous_latticeCharShear t l)) hc
    (fun l p => by rw [norm_mul, norm_latticeChar, mul_one])

/-- …and bounded by `∑ ‖c_l‖`, hence preserves joint integrability. -/
theorem integrable_tsum_latticeCharShear_mul (t : ℝ) {c : LatticeVec d → ℂ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Summable fun l : LatticeVec d => ‖c l‖)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d)) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (∑' l : LatticeVec d, c l * latticeChar l (p.1 + t • euclideanToX p.2)) * u p.1 p.2)
      (physProdMeasure d) := by
  refine hu.bdd_mul (c := ∑' l : LatticeVec d, ‖c l‖)
    (continuous_tsum_latticeCharShear t hc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have hnormfun : (fun l : LatticeVec d => ‖c l * latticeChar l (p.1 + t • euclideanToX p.2)‖)
      = fun l : LatticeVec d => ‖c l‖ := by
    funext l
    rw [norm_mul, norm_latticeChar, mul_one]
  refine (norm_tsum_le_tsum_norm (by rw [hnormfun]; exact hc)).trans_eq ?_
  rw [hnormfun]

/-- **The modulation identity for an `ℓ¹` superposition of modes.**

    physCoeff ((∑_l c_l · latticeChar l (· + t·)) · u) k η
      = ∑_l c_l · physCoeff u (k − l) (η − t·l) .

This is the one genuine interchange of the module: `integral_tsum_of_summable_integral_norm` on
`Limit.physProdMeasure d`, whose summable dominating family is `‖c_l‖ · ∫‖u‖` because the
character is unimodular.

Regime: every `d`, `t`, `k`, `η`; `c` absolutely summable and `u` jointly integrable. -/
theorem physCoeff_tsum_latticeCharShear_mul (t : ℝ) {c : LatticeVec d → ℂ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Summable fun l : LatticeVec d => ‖c l‖)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun z v => (∑' l : LatticeVec d, c l * latticeChar l (z + t • euclideanToX v))
        * u z v) k eta
      = ∑' l : LatticeVec d,
          c l * physCoeff u (k - l)
            (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := by
  classical
  set G : LatticeVec d → X d × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun l p => c l * latticeChar l (p.1 + t • euclideanToX p.2) * (u p.1 p.2 * mixedChar k eta p)
    with hG
  have hGint : ∀ l : LatticeVec d, Integrable (G l) (physProdMeasure d) := by
    intro l
    refine (integrable_mul_mixedChar hu k eta).bdd_mul (c := ‖c l‖)
      ((continuous_const.mul (continuous_latticeCharShear t l)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_latticeChar, mul_one]
  have hGnorm : ∀ l : LatticeVec d,
      (∫ p, ‖G l p‖ ∂(physProdMeasure d))
        = ‖c l‖ * ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) := by
    intro l
    have hpull : (∫ p, ‖c l‖ * ‖u p.1 p.2‖ ∂(physProdMeasure d))
        = ‖c l‖ * ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) :=
      MeasureTheory.integral_const_mul (‖c l‖)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖u p.1 p.2‖)
    have hcongr : (∫ p, ‖G l p‖ ∂(physProdMeasure d))
        = ∫ p, ‖c l‖ * ‖u p.1 p.2‖ ∂(physProdMeasure d) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      rw [hG]
      simp only [norm_mul, norm_latticeChar, norm_mixedChar, mul_one]
    rw [hcongr, hpull]
  have hGsum : Summable fun l : LatticeVec d => ∫ p, ‖G l p‖ ∂(physProdMeasure d) := by
    refine (hc.mul_right (∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))).congr fun l => ?_
    rw [hGnorm l]
  have hpt : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      (∑' l : LatticeVec d, c l * latticeChar l (p.1 + t • euclideanToX p.2)) * u p.1 p.2
          * mixedChar k eta p
        = ∑' l : LatticeVec d, G l p := by
    intro p
    rw [hG, mul_assoc, ← tsum_mul_right]
  have hterm : ∀ l : LatticeVec d,
      (∫ p, G l p ∂(physProdMeasure d))
        = c l * ∫ p, (latticeChar l (p.1 + t • euclideanToX p.2) * u p.1 p.2)
            * mixedChar k eta p ∂(physProdMeasure d) := by
    intro l
    have hpull : (∫ p, c l * ((latticeChar l (p.1 + t • euclideanToX p.2) * u p.1 p.2)
          * mixedChar k eta p) ∂(physProdMeasure d))
        = c l * ∫ p, (latticeChar l (p.1 + t • euclideanToX p.2) * u p.1 p.2)
            * mixedChar k eta p ∂(physProdMeasure d) :=
      MeasureTheory.integral_const_mul (c l)
        (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (latticeChar l (p.1 + t • euclideanToX p.2) * u p.1 p.2) * mixedChar k eta p)
    have hcongr : (∫ p, G l p ∂(physProdMeasure d))
        = ∫ p, c l * ((latticeChar l (p.1 + t • euclideanToX p.2) * u p.1 p.2)
            * mixedChar k eta p) ∂(physProdMeasure d) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      rw [hG]
      ring
    rw [hcongr, hpull]
  calc physCoeff (fun z v => (∑' l : LatticeVec d,
          c l * latticeChar l (z + t • euclideanToX v)) * u z v) k eta
      = ((boxCoeffConst d : ℝ) : ℂ) * ∫ p, (∑' l : LatticeVec d,
            c l * latticeChar l (p.1 + t • euclideanToX p.2)) * u p.1 p.2
              * mixedChar k eta p ∂(physProdMeasure d) :=
        physCoeff_eq_prodIntegral (integrable_tsum_latticeCharShear_mul t hc hu) k eta
    _ = ((boxCoeffConst d : ℝ) : ℂ)
          * ∫ p, (∑' l : LatticeVec d, G l p) ∂(physProdMeasure d) := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ((boxCoeffConst d : ℝ) : ℂ)
          * ∑' l : LatticeVec d, ∫ p, G l p ∂(physProdMeasure d) := by
        rw [integral_tsum_of_summable_integral_norm hGint hGsum]
    _ = ∑' l : LatticeVec d, ((boxCoeffConst d : ℝ) : ℂ) * ∫ p, G l p ∂(physProdMeasure d) :=
        (tsum_mul_left).symm
    _ = ∑' l : LatticeVec d, c l * physCoeff u (k - l)
          (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := by
        refine tsum_congr fun l => ?_
        rw [hterm l, ← physCoeff_latticeCharShear t l u k eta,
          physCoeff_eq_prodIntegral (integrable_latticeCharShear_mul t l hu) k eta]
        ring

/-! ## Shear covariance of the analysis map -/

/-- **The free-transport shear acts on `Limit.physCoeff` by a translation of the velocity
frequency.**

    physCoeff (fun z v => w (z + t·v) v) k η = physCoeff w k (η − t·k) .

**This is what replaces an integration by parts in position.**  The profile of a solution is
`g(z,v) = h(z + t·v, v)`, and the bracket `𝒟ₜ = ∂_v − t∂_z` that `Limit.dtMoment` names is exactly
`∂_v` read through this change of variables.  Proving the bracket identity directly would need the
position multiplier `Limit.physCoeff_coordDerivX`, whose domination hypothesis is **uniform in the
position variable** — a sup bound that the physical class `H^K_L` does not supply fibrewise (GATE
U4-a declined the product-domain embedding that would).  Transporting to the unsheared variables
first leaves only the *velocity* multiplier, whose hypotheses are fibrewise in `x` and free.

The engine is `Limit.integral_boxMeasure_shear_mul_boxChar` (the substitution `x ↦ x − t·v` in the
box integral of a `2π`-periodic integrand), read at `−t`, and the two Fubini swaps are
`MeasureTheory.integral_prod_symm`.

Regime: every `d`, `t`, `k`, `η`; `w` continuous and `2π`-periodic in position, with both `w` and
its shear jointly integrable on `Q_d × ℝ^d`. -/
theorem physCoeff_shear {w : X d → EuclideanSpace ℝ (Fin d) → ℂ} (t : ℝ)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => w x v)
    (hcont : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) => w p.1 p.2)
    (hw : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => w p.1 p.2) (physProdMeasure d))
    (hshear : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      w (p.1 + t • euclideanToX p.2) p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun z v => w (z + t • euclideanToX v) v) k eta
      = physCoeff w k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
  classical
  -- the single-fibre shear identity, at `−t`
  have hfibre : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫ x, w (x + t • euclideanToX v) v * boxChar k x
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        = Complex.exp (Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))
          * ∫ x, w x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    intro v
    have hneg := integral_boxMeasure_shear_mul_boxChar (g := w) hper hcont (-t) k v
    have hsub : ∀ x : X d, x - (-t) • euclideanToX v = x + t • euclideanToX v := by
      intro x
      rw [neg_smul, sub_neg_eq_add]
    have hleft : (∫ x, w (x - (-t) • euclideanToX v) v * boxChar k x
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        = ∫ x, w (x + t • euclideanToX v) v * boxChar k x
            ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [hsub x])
    have hconst : Complex.exp (-(Complex.I *
          ((⟪(-t) • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        = Complex.exp (Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)) := by
      apply congrArg Complex.exp
      rw [neg_smul, inner_neg_left]
      push_cast
      ring
    rw [hleft, hconst] at hneg
    exact hneg
  -- the two product integrals, fibrewise in `v`
  have hprodL : (∫ p, w (p.1 + t • euclideanToX p.2) p.2 * mixedChar k eta p
        ∂(physProdMeasure d))
      = ∫ v, (∫ x, w (x + t • euclideanToX v) v * mixedChar k eta (x, v)
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) ∂(volume :
            Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_prod_symm _ (integrable_mul_mixedChar
      (u := fun z v => w (z + t • euclideanToX v) v) hshear k eta)
  have hprodR : (∫ p, w p.1 p.2
        * mixedChar k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) p
        ∂(physProdMeasure d))
      = ∫ v, (∫ x, w x v
          * mixedChar k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) (x, v)
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) ∂(volume :
            Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_prod_symm _ (integrable_mul_mixedChar hw k
      (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))))
  -- the fibres agree
  have hinner : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫ x, w (x + t • euclideanToX v) v * mixedChar k eta (x, v)
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        = ∫ x, w x v
            * mixedChar k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) (x, v)
            ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    intro v
    have hL : (∫ x, w (x + t • euclideanToX v) v * mixedChar k eta (x, v)
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        = (∫ x, w (x + t • euclideanToX v) v * boxChar k x
            ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
          * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := by
      calc (∫ x, w (x + t • euclideanToX v) v * mixedChar k eta (x, v)
            ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
          = ∫ x, (w (x + t • euclideanToX v) v * boxChar k x)
              * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))
              ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
            integral_congr_ae (Filter.Eventually.of_forall fun x => by
              simp only [mixedChar_def]
              ring)
        _ = (∫ x, w (x + t • euclideanToX v) v * boxChar k x
              ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
            * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) :=
          MeasureTheory.integral_mul_const _ _
    have hR : (∫ x, w x v
          * mixedChar k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) (x, v)
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        = (∫ x, w x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
          * Complex.exp (-(Complex.I *
              ((⟪eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))) := by
      calc (∫ x, w x v
            * mixedChar k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) (x, v)
            ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
          = ∫ x, (w x v * boxChar k x)
              * Complex.exp (-(Complex.I *
                ((⟪eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
              ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
            integral_congr_ae (Filter.Eventually.of_forall fun x => by
              simp only [mixedChar_def]
              ring)
        _ = (∫ x, w x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
            * Complex.exp (-(Complex.I *
              ((⟪eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))) :=
          MeasureTheory.integral_mul_const _ _
    have hsplit : Complex.exp (-(Complex.I *
          ((⟪eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        = Complex.exp (Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))
          * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      rw [inner_sub_left]
      push_cast
      ring
    rw [hL, hR, hfibre v, hsplit]
    ring
  rw [physCoeff_eq_prodIntegral hshear k eta,
    physCoeff_eq_prodIntegral hw k (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))),
    hprodL, hprodR]
  apply congrArg (fun z : ℂ => ((boxCoeffConst d : ℝ) : ℂ) * z)
  exact integral_congr_ae (Filter.Eventually.of_forall hinner)

/-! ## The field on the characteristic line -/

/-- **The competitor's field, on the characteristic line, against one factor.**

    physCoeff ((z,v) ↦ physicalField W b t (z + t·v)_j · u z v) k η
      = ∑_l 𝓔(t,l)_j · physCoeff u (k − l) (η − t·l) ,

with `𝓔 = Limit.bareFieldCoeff W b t`.  `Limit.physicalField` is by definition the lattice
synthesis of `bareFieldCoeff` against `Limit.latticeChar`, so this is the previous lemma read at
`c = bareFieldCoeff W b t · j`.

Regime: every `d`, `W`, `b`, `t`, `j`, `k`, `η`; `ℓ¹` field coefficients and `u` jointly
integrable. -/
theorem physCoeff_physicalField_mul {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (t : ℝ)
    (j : Fin d) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hE : Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun z v => physicalField W b t (z + t • euclideanToX v) j * u z v) k eta
      = ∑' l : LatticeVec d, bareFieldCoeff W b t l j
          * physCoeff u (k - l)
              (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := by
  have hfield : ∀ (z : X d) (v : EuclideanSpace ℝ (Fin d)),
      physicalField W b t (z + t • euclideanToX v) j
        = ∑' l : LatticeVec d,
            bareFieldCoeff W b t l j * latticeChar l (z + t • euclideanToX v) :=
    fun _ _ => rfl
  have hfun : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        physicalField W b t (z + t • euclideanToX v) j * u z v)
      = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        (∑' l : LatticeVec d,
          bareFieldCoeff W b t l j * latticeChar l (z + t • euclideanToX v)) * u z v := by
    funext z v
    rw [hfield z v]
  rw [hfun]
  exact physCoeff_tsum_latticeCharShear_mul t hE hu k eta

/-- **The competitor's field against a `Fin d`-indexed family IS `Limit.shearDot`.**

    physCoeff ((z,v) ↦ ∑_j physicalField W b t (z + t·v)_j · U_j z v) k η
      = shearDot t (bareFieldCoeff W b t) (fun j => physCoeff (U j)) k η .

The only step beyond the previous lemma is exchanging the finite `j`-sum with the lattice `tsum`,
which is `tsum_sum` under the summability the field's `ℓ¹` bound and the `L¹` sup bound
`Limit.norm_physCoeff_le` supply.

Regime: every `d`, `W`, `b`, `t`, `k`, `η`; `ℓ¹` field coefficients in every component and every
`U j` jointly integrable. -/
theorem physCoeff_physicalField_shearDot {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (t : ℝ)
    {U : Fin d → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖)
    (hU : ∀ j : Fin d, Integrable
      (fun p : X d × EuclideanSpace ℝ (Fin d) => U j p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun z v => ∑ j : Fin d,
        physicalField W b t (z + t • euclideanToX v) j * U j z v) k eta
      = shearDot t (bareFieldCoeff W b t) (fun j => physCoeff (U j)) k eta := by
  classical
  -- the `j`-th piece is integrable, so `physCoeff` is additive over the finite sum
  have hpiece : ∀ j : Fin d, Integrable
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2) (physProdMeasure d) := by
    intro j
    have hfield : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2)
        = fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (∑' l : LatticeVec d,
            bareFieldCoeff W b t l j * latticeChar l (p.1 + t • euclideanToX p.2))
              * U j p.1 p.2 := rfl
    rw [hfield]
    exact integrable_tsum_latticeCharShear_mul t (hE j) (hU j)
  have hsumsplit : physCoeff (fun z v => ∑ j : Fin d,
        physicalField W b t (z + t • euclideanToX v) j * U j z v) k eta
      = ∑ j : Fin d, physCoeff (fun z v =>
          physicalField W b t (z + t • euclideanToX v) j * U j z v) k eta := by
    have hall : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ∑ j : Fin d, physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2)
        (physProdMeasure d) := integrable_finsetSum Finset.univ fun j _ => hpiece j
    have hexpand : (∫ p, (∑ j : Fin d,
          physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2)
            * mixedChar k eta p ∂(physProdMeasure d))
        = ∫ p, ∑ j : Fin d, ((physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2)
            * mixedChar k eta p) ∂(physProdMeasure d) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => by
        simp only [Finset.sum_mul])
    have hsplit2 : (∫ p, ∑ j : Fin d,
          ((physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2)
            * mixedChar k eta p) ∂(physProdMeasure d))
        = ∑ j : Fin d, ∫ p, ((physicalField W b t (p.1 + t • euclideanToX p.2) j * U j p.1 p.2)
            * mixedChar k eta p) ∂(physProdMeasure d) :=
      integral_finsetSum Finset.univ
        (fun j (_ : j ∈ Finset.univ) => integrable_mul_mixedChar
          (u := fun z v => physicalField W b t (z + t • euclideanToX v) j * U j z v)
          (hpiece j) k eta)
    rw [physCoeff_eq_prodIntegral hall k eta, hexpand, hsplit2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [physCoeff_eq_prodIntegral (hpiece j) k eta]
  have hswap : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      bareFieldCoeff W b t l j * physCoeff (U j) (k - l)
        (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) := by
    intro j
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_)
      ((hE j).mul_right (boxCoeffConst d * ∫ p, ‖U j p.1 p.2‖ ∂(physProdMeasure d)))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (norm_physCoeff_le (hU j) _ _) (norm_nonneg _)
  rw [hsumsplit, shearDot_apply]
  have hterm : ∀ j : Fin d, physCoeff (fun z v =>
        physicalField W b t (z + t • euclideanToX v) j * U j z v) k eta
      = ∑' l : LatticeVec d, bareFieldCoeff W b t l j
          * physCoeff (U j) (k - l)
              (eta - t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) :=
    fun j => physCoeff_physicalField_mul t j (hE j) (hU j) k eta
  rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j]
  exact (Summable.tsum_finsetSum fun j (_ : j ∈ Finset.univ) => hswap j).symm

end

end Limit

end LandauDamping
