import LandauDamping.Physical.MomentIntegrability
import AnalysisBase.Geometry.PeriodicBoxTranslation

/-!
# The velocity integral of a sheared profile, read off the characteristic line

`Limit.physCoeff` reads a physical function's mixed coefficient field by applying the velocity
analysis map in `v` and the box analysis map in `x`.  The uniqueness argument needs the special
value `η = t·k`: the **density** of a free-transport-sheared profile,

    ρ(t, x) = ∫_{ℝ^d} g(x − t·v, v) dv ,

has box coefficients that are exactly the profile's own coefficient field evaluated on the
characteristic line `η = t·k`.  That identity — blueprint item 19.15 — is what feeds the
competitor's field clause its `hrho`, and it is the analysis-side twin of
`Limit.HasMixedGevreyDecay.integral_pullbackReconstruction`.

## The mechanism, in one line

Fubini moves the `x`-integral inside; there the integrand is `2π`-periodic, so the box integral
is translation invariant (`AnalysisBase`'s
`PeriodicBoxIntegral.periodicBoxIntegral_sub_realShift_eq`), and the substitution `y = x − t·v`
factors the character as

    e^{−i⟪k, y + t·v⟫} = e^{−i⟪t·k, v⟫} · e^{−i⟪k, y⟫} ,

which is `Limit.fourierMode_sub_smul` up to the normalization `fourierMode` carries.  Reassembling
turns the inner velocity integral into the velocity transform at `η = t·k`.

Both Fubini steps are legitimate by `Limit.integrable_physMoment_of_memPhysHkEll` at `β = 0`; the
sheared integrand's product integrability is **not** assumed — it is derived from the unsheared one
by the same translation invariance applied to `‖g(·, v)‖` (`integral_boxMeasure_norm_sub`), so no
shear-invariance statement for `MemPhysHkEll` is needed here.

## Why the analysis character is re-declared

`Limit.boxChar k = e^{−i⟪k,·⟫}` is the conjugate of `Limit.latticeChar`, whose periodicity lives in
`LandauDamping/Physical/Field.lean` (blueprint item 19.13).  That file sits **downstream** of this
one — item 19.14 consumes item 19.15's conclusion — so importing it here would be a cycle; the
periodicity of the conjugate character is therefore proved locally, once.

## Regime

Every dimension `d`, every time `t : ℝ` (no horizon), every mode `k`.  The unconditional identity
`boxCoeff_velocityIntegral` holds for **every** `u` with no integrability hypothesis, because both
sides are the same Bochner integral; the shear identity needs `g ∈ H^K_L` with `d < 2L` and
`2π`-periodicity in position.

## Fidelity

Helpers; no source `label:`.  Blueprint item 19.15.

## Main declarations

* `boxChar`, `periodicX2pi_boxChar`, `boxChar_sub_smul` — the analysis character and its two facts.
* `boxCoeff_velocityIntegral` — the zeroth velocity frequency *is* the velocity integral.
* `boxCoeff_velocityIntegral_shear` — **the characteristic-line identity** (item 19.15).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The analysis character of `boxCoeff` -/

/-- **The analysis character** `e^{−i⟪k,x⟫}` that `Limit.boxCoeff` integrates against — the
conjugate of `Limit.latticeChar`, spelled exactly as it appears inside `boxCoeff`.

Regime: every `d`, `k`, `x`; unimodular everywhere. -/
def boxChar (k : LatticeVec d) (x : X d) : ℂ :=
  Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))

theorem boxChar_def (k : LatticeVec d) (x : X d) :
    boxChar k x = Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) := rfl

/-- `boxCoeff` is the box-measure integral against `boxChar`; a re-spelling, definitionally. -/
theorem boxCoeff_eq_boxMeasure_integral (u : X d → ℂ) (k : LatticeVec d) :
    boxCoeff u k
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
        * ∫ x, u x * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := rfl

/-- The analysis character is unimodular.

The underlying `‖e^{−i r}‖ = 1` for real `r` is **not** re-declared here: the public name
`Limit.norm_exp_neg_I_mul_ofReal` already belongs to `LandauDamping/Physical/Multiplier.lean`, a
sibling of this module that neither imports it nor is imported by it, so a second declaration of
that name in `LandauDamping.Limit` would be a duplicate the moment both reach `All.lean`.  The
two-line computation is therefore written out here and again at the one interior use site. -/
@[simp] theorem norm_boxChar (k : LatticeVec d) (x : X d) : ‖boxChar k x‖ = 1 := by
  rw [boxChar_def, show -(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))
      = ((-(∑ i, (k i : ℝ) * x i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_boxChar (k : LatticeVec d) : Continuous (boxChar (d := d) k) := by
  have hdot : Continuous (fun x : X d => (∑ i, (k i : ℝ) * x i : ℝ)) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hdot)).neg)

/-- **The analysis character is `2π`-periodic.**  The lattice shift contributes `e^{−2πin} = 1`.

The companion statement for `Limit.latticeChar` lives in `LandauDamping/Physical/Field.lean`,
which is downstream of this module (item 19.14 consumes item 19.15), so it cannot be imported
here; see the module docstring. -/
theorem periodicX2pi_boxChar (k : LatticeVec d) : PeriodicX2pi (boxChar (d := d) k) := by
  intro m z
  have hshift : ∀ i : Fin d, (z + twoPiShift m) i = z i + 2 * Real.pi * ((m i : ℤ) : ℝ) :=
    fun _ => rfl
  have hdot : (∑ i, (k i : ℝ) * (z + twoPiShift m) i)
      = (∑ i, (k i : ℝ) * z i) + 2 * Real.pi * ((∑ i, k i * m i : ℤ) : ℝ) := by
    simp only [hshift]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hexp : Complex.exp (-(Complex.I
      * ((2 * Real.pi * ((∑ i, k i * m i : ℤ) : ℝ) : ℝ) : ℂ))) = 1 := by
    have hrw : (-(Complex.I * ((2 * Real.pi * ((∑ i, k i * m i : ℤ) : ℝ) : ℝ) : ℂ)))
        = ((-(∑ i, k i * m i) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hrw, Complex.exp_int_mul_two_pi_mul_I]
  rw [boxChar_def, boxChar_def, hdot]
  push_cast
  push_cast at hexp
  rw [mul_add, neg_add, Complex.exp_add, hexp, mul_one]

/-- **The character factorization on the characteristic line.**  Shifting the position by the
free-transport displacement `t·v` multiplies the analysis character by the velocity character at
the trace frequency `t·k`.

This is `Limit.fourierMode_sub_smul` with `fourierMode`'s normalization cancelled and the
frequency conjugated; the character algebra is not redone. -/
theorem boxChar_sub_smul (t : ℝ) (k : LatticeVec d) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    boxChar k x
      = Complex.exp (-(Complex.I *
          ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        * boxChar k (x - t • euclideanToX v) := by
  have hbase := fourierMode_sub_smul t k x v
  rw [fourierMode_def, fourierMode_def] at hbase
  have hN : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hb2 : ((fourierModeNormalization d : ℝ) : ℂ)
      * Complex.exp (Complex.I * ((mixedIntRealDot k (x - t • euclideanToX v) : ℝ) : ℂ))
      = ((fourierModeNormalization d : ℝ) : ℂ)
        * (Complex.exp (-(Complex.I *
            ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
          * Complex.exp (Complex.I * ((mixedIntRealDot k x : ℝ) : ℂ))) := by
    rw [hbase]
    ring
  have hcancel := mul_left_cancel₀ hN hb2
  rw [mixedIntRealDot_def, mixedIntRealDot_def] at hcancel
  have hnechar : Complex.exp (Complex.I *
      ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [boxChar_def, boxChar_def]
  simp only [Complex.exp_neg]
  rw [hcancel, Complex.exp_neg, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hnechar,
    one_mul]

/-! ## Integrability on the position box -/

/-- Every continuous function is integrable on the position box: the box measure is Lebesgue
measure restricted to the compact cube `[0, 2π]^d`. -/
theorem integrable_boxMeasure_of_continuous {f : X d → ℂ} (hf : Continuous f) :
    Integrable f (CylinderFourier.Internal.TorusBox.boxMeasure d) := by
  rw [CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox]
  have hK : IsCompact (PeriodicBoxIntegral.periodicBox d) := by
    rw [PeriodicBoxIntegral.periodicBox]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact hf.locallyIntegrable.integrableOn_isCompact hK

/-- The same, in the `periodicBox` spelling the `AnalysisBase` translation lemma consumes. -/
theorem integrable_periodicBox_of_continuous {f : X d → ℂ} (hf : Continuous f) :
    Integrable f ((volume : Measure (X d)).restrict (PeriodicBoxIntegral.periodicBox d)) := by
  have h := integrable_boxMeasure_of_continuous hf
  rwa [CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox] at h

/-- **Translation invariance of the box integral of the modulus** of a continuous `2π`-periodic
function.  This is `AnalysisBase`'s complex-valued translation lemma applied to `x ↦ (‖f x‖ : ℂ)`;
it is what makes the sheared Fubini hypothesis derivable from the unsheared one. -/
theorem integral_boxMeasure_norm_sub {f : X d → ℂ} (hper : PeriodicX2pi f)
    (hcont : Continuous f) (a : X d) :
    (∫ x, ‖f (x - a)‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = ∫ x, ‖f x‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
  set G : X d → ℂ := fun x => ((‖f x‖ : ℝ) : ℂ) with hG
  have hGcont : Continuous G := Complex.continuous_ofReal.comp hcont.norm
  have hGsubcont : Continuous (fun x : X d => G (x - a)) :=
    hGcont.comp (continuous_id.sub continuous_const)
  have hGper : PeriodicX2pi G := by
    intro m x
    change ((‖f (x + twoPiShift m)‖ : ℝ) : ℂ) = ((‖f x‖ : ℝ) : ℂ)
    rw [hper m x]
  have hbase := PeriodicBoxIntegral.periodicBoxIntegral_sub_realShift_eq (F := G) (a := a)
    hGper (integrable_periodicBox_of_continuous hGcont)
    (integrable_periodicBox_of_continuous hGsubcont)
  have hmeas : CylinderFourier.Internal.TorusBox.boxMeasure d
      = (volume : Measure (X d)).restrict (PeriodicBoxIntegral.periodicBox d) :=
    CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox d
  have hL : PeriodicBoxIntegral.boxIntegral (fun x : X d => G (x - a))
      = ((∫ x, ‖f (x - a)‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) : ℝ) : ℂ) := by
    rw [PeriodicBoxIntegral.boxIntegral, hmeas]
    exact integral_ofReal
  have hR : PeriodicBoxIntegral.boxIntegral G
      = ((∫ x, ‖f x‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) : ℝ) : ℂ) := by
    rw [PeriodicBoxIntegral.boxIntegral, hmeas]
    exact integral_ofReal
  rw [hL, hR] at hbase
  exact_mod_cast hbase

/-- **The translation step, fibre by fibre.**  For a continuous profile that is `2π`-periodic in
position, the box integral of the sheared fibre against the analysis character is the unsheared
box integral times the velocity character at the trace frequency `t·k`.

This is `AnalysisBase`'s `periodicBoxIntegral_sub_realShift_eq` applied to
`x ↦ g(x,v)·e^{−i⟪k,x⟫}·e^{−i⟪t·k,v⟫}`, whose `a`-shift is exactly `g(x−a,v)·e^{−i⟪k,x⟫}` by
`boxChar_sub_smul`.

Regime: every `d`, `t`, `k`, `v`; `g` continuous and `2π`-periodic in position. -/
theorem integral_boxMeasure_shear_mul_boxChar
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun x : X d => g x v))
    (hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2))
    (t : ℝ) (k : LatticeVec d) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, g (x - t • euclideanToX v) v * boxChar k x
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = Complex.exp (-(Complex.I *
          ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ)))
        * ∫ x, g x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
  classical
  set a : X d := t • euclideanToX v with ha
  set c : ℂ := Complex.exp (-(Complex.I *
    ((⟪t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)), v⟫ : ℝ) : ℂ))) with hc
  set F : X d → ℂ := fun x => g x v * boxChar k x * c with hF
  have hgv : Continuous (fun x : X d => g x v) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hFcont : Continuous F := (hgv.mul (continuous_boxChar k)).mul continuous_const
  have hFsubcont : Continuous (fun x : X d => F (x - a)) :=
    hFcont.comp (continuous_id.sub continuous_const)
  have hFper : PeriodicX2pi F := by
    intro m x
    have hgper : g (x + twoPiShift m) v = g x v := hper v m x
    change g (x + twoPiShift m) v * boxChar k (x + twoPiShift m) * c = g x v * boxChar k x * c
    rw [hgper, periodicX2pi_boxChar k m x]
  have hbase := PeriodicBoxIntegral.periodicBoxIntegral_sub_realShift_eq (F := F) (a := a)
    hFper (integrable_periodicBox_of_continuous hFcont)
    (integrable_periodicBox_of_continuous hFsubcont)
  have hmeas : CylinderFourier.Internal.TorusBox.boxMeasure d
      = (volume : Measure (X d)).restrict (PeriodicBoxIntegral.periodicBox d) :=
    CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox d
  have hFsub : ∀ x : X d, F (x - a) = g (x - a) v * boxChar k x := by
    intro x
    change g (x - a) v * boxChar k (x - a) * c = g (x - a) v * boxChar k x
    rw [hc, boxChar_sub_smul t k x v]
    ring
  calc (∫ x, g (x - a) v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = PeriodicBoxIntegral.boxIntegral (fun x : X d => F (x - a)) := by
        rw [PeriodicBoxIntegral.boxIntegral, ← hmeas]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hFsub x).symm)
    _ = PeriodicBoxIntegral.boxIntegral F := hbase
    _ = ∫ x, F x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
        rw [PeriodicBoxIntegral.boxIntegral, hmeas]
    _ = (∫ x, g x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) * c :=
        integral_mul_const _ _
    _ = c * ∫ x, g x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
        mul_comm _ _

/-! ## The zeroth velocity frequency -/

/-- **The zeroth velocity frequency of the analysis map is the velocity integral.**

Unconditional: no integrability hypothesis is needed, because the two sides are the *same*
Bochner integral — the character at `η = 0` is the constant `1` at every `v`, so the identity
holds at the junk value too.

Regime: every `d`, `u`, `k`. -/
theorem boxCoeff_velocityIntegral (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (k : LatticeVec d) :
    boxCoeff (fun x => ∫ v : EuclideanSpace ℝ (Fin d), u x v) k = physCoeff u k 0 := by
  rw [physCoeff_apply]
  have hfun : (fun x : X d => ∫ v : EuclideanSpace ℝ (Fin d), u x v)
      = fun x : X d => velocityAnalysis (u x) 0 := by
    funext x
    rw [velocityAnalysis_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp
  rw [hfun]

/-! ## The characteristic-line identity -/

/-- **Blueprint item 19.15.  The characteristic-line identity.**

The box coefficient of the velocity integral of a free-transport-sheared profile is the profile's
own coefficient field evaluated on the characteristic line `η = t·k`:

    boxCoeff (x ↦ ∫ g(x − t·v, v) dv) k = physCoeff g k (t·k) .

Both Fubini steps rest on `integrable_physMoment_of_memPhysHkEll` at `β = 0` (hence `hL`), and
the `x`-substitution on translation invariance of the box integral for the `2π`-periodic
integrand (hence `hper`).

Regime: every `d`, `K`, `L` with `d < 2L`, every `t : ℝ` and mode `k`; `g` `2π`-periodic in
position and in the physical class `H^K_L`. -/
theorem boxCoeff_velocityIntegral_shear {K L : ℕ}
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun x : X d => g x v))
    (hg : MemPhysHkEll K L g) (hL : d < 2 * L)
    (t : ℝ) (k : LatticeVec d) :
    boxCoeff (fun x => ∫ v : EuclideanSpace ℝ (Fin d),
        g (x - t • euclideanToX v) v) k
      = physCoeff g k (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
  classical
  set μ : Measure (X d) := CylinderFourier.Internal.TorusBox.boxMeasure d with hμ
  set η : EuclideanSpace ℝ (Fin d) :=
    t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)) with hη
  -- continuity of the profile and of its fibres
  have hgc : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2) :=
    hg.contDiff.continuous
  have hgv : ∀ v : EuclideanSpace ℝ (Fin d), Continuous (fun x : X d => g x v) := fun v =>
    hgc.comp (continuous_id.prodMk continuous_const)
  have hetx : Continuous (euclideanToX : EuclideanSpace ℝ (Fin d) → X d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous
  -- the joint integrability of the *unsheared* profile
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  have hgint0 := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
    (by rw [hsum0]; exact Nat.zero_le L) (by rw [hsum0]; simpa using hL) hg
  have hgint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2)
      (μ.prod volume) := by
    rw [hμ, ← physProdMeasure_def]
    simpa [physMoment_zero] using hgint0
  -- the sheared integrand, and its product integrability
  have hH1cont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      g (p.1 - t • euclideanToX p.2) p.2 * boxChar k p.1) := by
    have hshear : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ((p.1 - t • euclideanToX p.2 : X d), p.2)) :=
      (continuous_fst.sub ((hetx.comp continuous_snd).const_smul t)).prodMk continuous_snd
    exact (hgc.comp hshear).mul ((continuous_boxChar k).comp continuous_fst)
  have hH1 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      g (p.1 - t • euclideanToX p.2) p.2 * boxChar k p.1) (μ.prod volume) := by
    refine (integrable_prod_iff' hH1cont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun v => ?_
      have hsub : Continuous (fun x : X d => x - t • euclideanToX v) :=
        continuous_id.sub continuous_const
      have hfib : Continuous (fun x : X d => g (x - t • euclideanToX v) v * boxChar k x) :=
        ((hgv v).comp hsub).mul (continuous_boxChar k)
      exact integrable_boxMeasure_of_continuous hfib
    · have hnorm : ∀ v : EuclideanSpace ℝ (Fin d),
          (∫ x, ‖g (x - t • euclideanToX v) v * boxChar k x‖ ∂μ) = ∫ x, ‖g x v‖ ∂μ := by
        intro v
        have h1 : ∀ x : X d, ‖g (x - t • euclideanToX v) v * boxChar k x‖
            = ‖(fun y : X d => g y v) (x - t • euclideanToX v)‖ := by
          intro x
          rw [norm_mul, norm_boxChar, mul_one]
        rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
        exact integral_boxMeasure_norm_sub (hper v) (hgv v) (t • euclideanToX v)
      simp_rw [hnorm]
      exact hgint.integral_norm_prod_right
  -- the unsheared integrand against both characters
  have hH2cont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      g p.1 p.2 * Complex.exp (-(Complex.I * ((⟪η, p.2⟫ : ℝ) : ℂ))) * boxChar k p.1) := by
    have hinner : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => (⟪η, p.2⟫ : ℝ)) :=
      (continuous_const.inner continuous_id).comp continuous_snd
    have hchar : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(Complex.I * ((⟪η, p.2⟫ : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hinner)).neg)
    exact (hgc.mul hchar).mul ((continuous_boxChar k).comp continuous_fst)
  have hH2 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      g p.1 p.2 * Complex.exp (-(Complex.I * ((⟪η, p.2⟫ : ℝ) : ℂ))) * boxChar k p.1)
      (μ.prod volume) := by
    have hunit : ∀ r : ℝ, ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := fun r => by
      rw [show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    refine hgint.mono hH2cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_boxChar, hunit, mul_one, mul_one]
  -- the computation
  rw [physCoeff_apply, boxCoeff_eq_boxMeasure_integral, boxCoeff_eq_boxMeasure_integral]
  congr 1
  calc (∫ x, (∫ v : EuclideanSpace ℝ (Fin d), g (x - t • euclideanToX v) v) * boxChar k x ∂μ)
      = ∫ x, (∫ v : EuclideanSpace ℝ (Fin d),
          g (x - t • euclideanToX v) v * boxChar k x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        exact (integral_mul_const (boxChar k x) _).symm
    _ = ∫ v : EuclideanSpace ℝ (Fin d), (∫ x, g (x - t • euclideanToX v) v * boxChar k x ∂μ) :=
        integral_integral_swap hH1
    _ = ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(Complex.I * ((⟪η, v⟫ : ℝ) : ℂ)))
            * (∫ x, g x v * boxChar k x ∂μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        exact integral_boxMeasure_shear_mul_boxChar hper hgc t k v
    _ = ∫ v : EuclideanSpace ℝ (Fin d), (∫ x,
          g x v * Complex.exp (-(Complex.I * ((⟪η, v⟫ : ℝ) : ℂ))) * boxChar k x ∂μ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        symm
        calc (∫ x, g x v * Complex.exp (-(Complex.I * ((⟪η, v⟫ : ℝ) : ℂ))) * boxChar k x ∂μ)
            = ∫ x, Complex.exp (-(Complex.I * ((⟪η, v⟫ : ℝ) : ℂ)))
                * (g x v * boxChar k x) ∂μ :=
              integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
          _ = Complex.exp (-(Complex.I * ((⟪η, v⟫ : ℝ) : ℂ)))
                * ∫ x, g x v * boxChar k x ∂μ := integral_const_mul _ _
    _ = ∫ x, (∫ v : EuclideanSpace ℝ (Fin d),
          g x v * Complex.exp (-(Complex.I * ((⟪η, v⟫ : ℝ) : ℂ))) * boxChar k x) ∂μ :=
        (integral_integral_swap hH2).symm
    _ = ∫ x, velocityAnalysis (g x) η * boxChar k x ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [velocityAnalysis_def]
        exact integral_mul_const (boxChar k x) _

end

end Limit

end LandauDamping
