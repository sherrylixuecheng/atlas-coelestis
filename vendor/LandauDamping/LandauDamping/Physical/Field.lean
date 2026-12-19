import AnalysisBase.Geometry.PeriodicBoxTranslation
import LandauDamping.Physical.Analysis
import LandauDamping.Physical.BoxTranslation
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density

/-!
# The competitor's electric field as a torus convolution

`Limit.physicalField` is this repository's electric field, and it is spelled in *coefficient*
space: a lattice series `∑_k (−i k_j Ŵ(k) b(k, tk)) e^{ik·x}` against `Limit.latticeChar`.  The
source (`cleanLD.tex`, the classical-solution definition) spells the same object in *physical*
space, as the torus convolution `E = ∇W ∗ (ρ − n₀)`.  GATE U2-a fixes the public statement to use
the physical spelling, so this module supplies the convolution and the bridge between the two.

## Contents

* `Limit.torusConv Kern u x = ∫_{Q_d} Kern (x − y) · u y dy` — the convolution on the source box
  `Q_d = (0, 2π]^d`, with its periodicity.
* `Limit.torusConv_latticeChar` — the single-mode identity, the engine: convolving against a pure
  character `e^{il·y}` returns the character times `(2π)^d · (2π)^{-d/2} · boxCoeff Kern l`.
* `Limit.boxCoeff_torusConv` — the convolution theorem in the `boxCoeff` normalization.
* `Limit.torusConv_gradW_eq_physicalField` — the bridge, item 19.14.
* `Limit.physFieldOfDensity` — GATE U2-c's field, the lattice synthesis of `−i k_j Ŵ(k)·ρ̂(k)`
  against the *mass-one* coefficient `Limit.massOneCoeff`, with
  `Limit.physFieldOfDensity_eq_physicalField` and `Limit.physFieldOfDensity_eq_physicalField_of_ne`
  its unconditional bridges to the coefficient-space field (the second reading the coefficient
  identification only off the zero mode, which is all the field symbol's factor `k_j` ever needs)
  and `Limit.torusConv_gradW_eq_physFieldOfDensity` its fidelity anchor: on kernels regular enough
  for a real-space convolution, the defined field *is* `∇W ∗ (ρ − n₀)`.

The box's integrability, the reflected-translation invariance of its integral and the lattice
character's algebra were split out to `LandauDamping/Physical/BoxTranslation.lean`
(`HYG-R10-physical-consolidation` item (4)); they have no convolution content.

## The sign lives in the kernel, and the blueprint's stated sign was wrong

**Finding (derived here, not transcribed).**  `_formalization/r10_physical_uniqueness.blueprint.md`
item 19.14 states the kernel hypothesis as `boxCoeff (gradW j) k = Complex.I * (k j) * W k`.  That
is the **opposite** of what the repo's own `Limit.bareFieldCoeff` forces, and the blueprint's own
instruction (risk R4) is that the repair goes into the symbol stated in the hypothesis.  So
`Limit.torusConv_gradW_eq_physicalField` carries

    hgradW : ∀ k, boxCoeff gradW k = -(Complex.I * (k j) * W k) .

The derivation, in the mass-one coefficient `c_k(f) := (2π)^{-d} ∫_{Q_d} f e^{-i⟪k,·⟫}` (so that
`f = ∑_k c_k(f) e^{i⟪k,·⟫}` and `boxCoeff f k = ν_d⁻¹ c_k(f)` with `ν_d = (2π)^{-d/2}`):

* `physicalField W b t · j = ∑_k (−i k_j Ŵ(k) · bareTrace b t k) e^{i⟪k,·⟫}`, so
  `c_k(physicalField) = −i k_j Ŵ(k) · bareTrace b t k` (`Limit.bareFieldCoeff`).
* `c_k(torusConv Kern u) = (2π)^d · c_k(Kern) · c_k(u)` (`Limit.boxCoeff_torusConv`).
* `hrho` gives `c_k(ρ − n₀) = ν_d · bareTrace b t k`.
* Matching, and using `(2π)^d ν_d = ν_d⁻¹`: `c_k(gradW) = −i k_j Ŵ(k) · ν_d`, i.e.
  `boxCoeff gradW k = −i k_j Ŵ(k)`.

**The `ν_d` in `hrho` is where the field leg's mode normalization was unplaced**
(`MATH-R10-competitor-field-mode-normalization`, closed by this module together with
`Limit.massOneCoeff`).  `bareTrace b t k` is the *mass-one* coefficient of the density the
coefficient field represents — `Limit.physicalDensity b t = ∑_k bareTrace b t k · latticeChar k`
is a synthesis against the unnormalized character, so its own `c_k` is `bareTrace b t k` on the
nose — whereas the competitor's family is `ν_d·physCoeff` (the convention
`MATH-R10-competitor-coefficient-convention` pins).  So the physically satisfiable form of `hrho`
is `c_k(ρ − n₀) = bareTrace b t k`, **without** the `ν_d`, and redoing the same match with it
moves that factor onto the kernel:

    (2π)^d · c_k(gradW) = −i k_j Ŵ(k) ,   equivalently   boxCoeff gradW k = ν_d · (−i k_j Ŵ(k)) .

That is the hypothesis of `Limit.torusConv_gradW_eq_physFieldOfDensity` below, and it is the form
in which the sign and the normalization are *both* derived rather than transcribed.  The landed
`torusConv_gradW_eq_physicalField` is unchanged and remains correct as a conditional statement —
its two hypotheses are stated in the `boxCoeff` pairing throughout, consistently — but it is the
`physFieldOfDensity` form that a physical competitor's own density can actually meet, and that is
the one on the public path.

**Equivalently: the repo's abstract symbol `W k` is *minus* the box coefficient of the interaction
kernel**, `boxCoeff W_kernel k = −W k`.  A reader comparing with the source's `E = ∇W ∗ (ρ − n₀)`
must be told where the sign lives, and it lives there.  This is the same convention already pinned
one layer down by `Limit.texFieldCoeff_neg` (`PhysicalPDE/Density.lean`), which says
`texFieldCoeff (fun k => −Ŵ(k)) = bareFieldCoeff W`; the present module is that statement carried
through a genuine physical convolution rather than through a symbol.

## Regime

Every `d`.  The convolution is a Bochner integral over the box, hence junk (`0`) where its
integrand is not integrable; the kernel hypotheses throughout are `Continuous` + `PeriodicX2pi`,
which on the `2π`-cover is equivalent to continuity on the torus and hence gives boundedness
(`Limit.exists_norm_bound_of_continuous_periodic`).  Since `Q_d` has finite measure `(2π)^d`,
every integrand appearing below is bounded on a finite measure space and integrability is free.
No decay, smallness or Gevrey hypothesis appears anywhere in this file.

## Fidelity

Helpers throughout; no source `label:`.  The named results are blueprint items 19.13a
(`torusConv`), 19.13b (`boxCoeff_torusConv`) and 19.14
(`torusConv_gradW_eq_physicalField`).  The one divergence from the approved blueprint is the sign
of `hgradW`, recorded above and on the module page.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The torus convolution -/

/-- **The torus convolution on the source box**, `(Kern ∗ u)(x) = ∫_{Q_d} Kern(x − y) u(y) dy`.

This is the literal `∇W ∗ (ρ − n₀)` of the source's own display; GATE U2-a fixes the public
uniqueness statement to use it rather than the Fourier-symbol operator.

Regime: every `d`, `Kern`, `u`, `x`.  A Bochner integral over `Q_d = (0, 2π]^d`, hence junk (`0`)
where the integrand is not integrable. -/
def torusConv (Kern u : X d → ℂ) (x : X d) : ℂ :=
  ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, Kern (x - y) * u y

theorem torusConv_def (Kern u : X d → ℂ) (x : X d) :
    torusConv Kern u x
      = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, Kern (x - y) * u y := rfl

/-- The convolution inherits the kernel's periodicity, with no hypothesis on `u` and no measure
theory: `Kern ((x + twoPiShift m) − y) = Kern ((x − y) + twoPiShift m) = Kern (x − y)` pointwise.

Regime: every `d`, every `2π`-periodic `Kern`, every `u`. -/
theorem periodicX2pi_torusConv {Kern u : X d → ℂ} (hKper : PeriodicX2pi Kern) :
    PeriodicX2pi (torusConv Kern u) := by
  intro m x
  have hfun : (fun y : X d => Kern (x + twoPiShift m - y) * u y)
      = fun y : X d => Kern (x - y) * u y := by
    funext y
    have hy : x + twoPiShift m - y = x - y + twoPiShift m := by abel
    rw [hy, hKper m (x - y)]
  rw [torusConv_def, torusConv_def, hfun]

/-! ## The field as the source displays it: synthesis of the coefficient product -/

/-- **The electric field of a density, defined the way `cleanLD.tex` itself displays it.**

    E_j(x) = ∑_k (−i k_j Ŵ(k)) · ρ̂(k) · e^{i⟪k,x⟫}

i.e. the lattice synthesis of the *product* of the two operands' Fourier coefficients.  This is
the ordinary convolution theorem taken as the **definition** of `∇W ∗ ρ`, rather than derived
from a real-space integral, and it is what the source's own displayed formula says.

**Why this and not `Limit.torusConv`.**  `∇W`'s coefficients decay only like `C_W|k|^{-1}` under
the source's hypothesis `|Ŵ(k)| ≤ C_W|k|^{-2}`, so `∇W` is not continuous and, for `d ≥ 2`, not
even `L²` — it is a genuine distribution.  A real-space convolution against it therefore needs a
regularity hypothesis on `∇W` that `cleanLD.tex` never supplies.  Defining the field from the
coefficient product needs **nothing** beyond the source's own decay hypothesis: the synthesis
converges because `Ŵ(k)·ρ̂(k)` inherits the *density's* regularity, which is what the competitor's
`H^K_ℓ` membership supplies.  No hypothesis on `∇W` as a physical-space function is ever required.

**`ρ̂` is the mass-one coefficient, and that placement is forced** (`MATH-R10-competitor-field-
mode-normalization`, closed here).  `Limit.massOneCoeff` is the textbook `(2π)^{-d}∫_Q ρ e^{-ik·}`,
i.e. Mathlib's `UnitAddTorus.mFourierCoeff`; it is the coefficient adapted to the *unnormalized*
character `Limit.latticeChar`, which is the character this synthesis — and
`Limit.physicalDensity`, and `Limit.physicalField` — sums against.  Writing `Limit.boxCoeff` here
instead would insert a spurious `ν_d^{-1} = (2π)^{d/2}`: `boxCoeff` is normalized for the *other*
character `Limit.fourierMode = ν_d e^{i⟪k,·⟫}`.  See `physFieldOfDensity_eq_physicalField` for the
consequence, which is what pins it: a density and a coefficient field represent the same physical
object exactly when their mass-one coefficients agree.

Regime: every `d`, `W`, `rho`, `x`, `j`.  A `tsum`, hence junk (`0`) off summability; nothing here
asserts convergence. -/
def physFieldOfDensity (W : LatticeVec d → ℂ) (rho : X d → ℂ) (x : X d) (j : Fin d) : ℂ :=
  ∑' k : LatticeVec d,
    -(Complex.I * ((k j : ℝ) : ℂ) * W k) * massOneCoeff rho k * latticeChar k x

theorem physFieldOfDensity_def (W : LatticeVec d → ℂ) (rho : X d → ℂ) (x : X d) (j : Fin d) :
    physFieldOfDensity W rho x j
      = ∑' k : LatticeVec d,
          -(Complex.I * ((k j : ℝ) : ℂ) * W k) * massOneCoeff rho k * latticeChar k x := rfl

/-- **The bridge to the repository's coefficient-space field, and it is UNCONDITIONAL.**

Given only that the density's *mass-one* coefficients are the coefficient field's free-transport
trace, the two objects agree term by term, so no summability, no continuity and no regularity
hypothesis on `∇W` enters — contrast `Limit.torusConv_gradW_eq_physicalField`, which needs all
three.

**The hypothesis is exactly satisfiable, and that is the point** (`MATH-R10-competitor-field-mode-
normalization`).  `Limit.physicalDensity b t = ∑_k bareTrace b t k · latticeChar k` is a lattice
synthesis against the unnormalized character, so `bareTrace b t k` *is* its mass-one coefficient;
`hrho` therefore says precisely "`rho` has the same Fourier coefficients as the coefficient
field's own density".  Stated with `Limit.boxCoeff` instead, it would demand
`ν_d^{-1}·(the coefficient) = bareTrace`, which the honest physical density of a competitor
whose family is `Limit.physCompetitorFamily` (i.e. `ν_d·physCoeff`, the convention
`MATH-R10-competitor-coefficient-convention` pins) cannot meet.

Regime: every `d`, `W`, `b`, `rho`, `t`, `j`, `x`. -/
theorem physFieldOfDensity_eq_physicalField {W : LatticeVec d → ℂ} {b : MixedCoeffField d d}
    {rho : X d → ℂ} {t : ℝ} {j : Fin d}
    (hrho : ∀ k : LatticeVec d, massOneCoeff rho k = bareTrace b t k) (x : X d) :
    physFieldOfDensity W rho x j = physicalField W b t x j := by
  rw [physFieldOfDensity_def, physicalField]
  refine tsum_congr fun k => ?_
  rw [hrho k, bareFieldCoeff]
  push_cast
  ring

/-- **The bridge, with the coefficient identification asked only off the zero mode.**

The zero mode contributes `−i·0·Ŵ(0)·(…) = 0` to *both* series — the field symbol carries the
factor `k_j` — so the hypothesis is never read there.  That is what makes the bridge usable at a
physical competitor: its density differs from the profile's velocity integral by the constant
`∫f⁰ − n₀`, which lives on the zero mode alone.

Regime: every `d`, `W`, `b`, `rho`, `t`, `j`, `x`. -/
theorem physFieldOfDensity_eq_physicalField_of_ne {W : LatticeVec d → ℂ}
    {b : MixedCoeffField d d} {rho : X d → ℂ} {t : ℝ} {j : Fin d}
    (hrho : ∀ k : LatticeVec d, k ≠ 0 → massOneCoeff rho k = bareTrace b t k) (x : X d) :
    physFieldOfDensity W rho x j = physicalField W b t x j := by
  rw [physFieldOfDensity_def, physicalField]
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · have hzr : ((k j : ℝ) : ℂ) = 0 := by
      rw [hk]
      norm_num
    have hzi : ((k j : ℤ) : ℂ) = 0 := by
      rw [hk]
      norm_num
    rw [bareFieldCoeff, hzr, hzi]
    ring
  · rw [hrho k hk, bareFieldCoeff]
    push_cast
    ring

/-! ## The single-mode identity -/

/-- **The engine: the convolution of a periodic kernel against a pure lattice character.**

    (Kern ∗ e_l)(x) = (2π)^d · (2π)^{-d/2} · boxCoeff Kern l · e^{i⟪l,x⟫} .

The character is an eigenfunction of the convolution, with eigenvalue `(2π)^d ν_d boxCoeff Kern l`
— which in the mass-one normalization `c_l` is the familiar `(2π)^d c_l(Kern)`.  The proof is the
substitution `w = x − y` (`Limit.setIntegral_sourceBox_sub_eq_of_periodic`) after factoring
`latticeChar l (x − w) = latticeChar l x · e^{-i⟪l,w⟫}`.

Regime: every `d`, every continuous `2π`-periodic `Kern`, every mode `l`, every `x`. -/
theorem torusConv_latticeChar {Kern : X d → ℂ} (hKcont : Continuous Kern)
    (hKper : PeriodicX2pi Kern) (l : LatticeVec d) (x : X d) :
    torusConv Kern (fun y => latticeChar l y) x
      = (((2 * Real.pi) ^ d : ℝ) : ℂ) * ((fourierModeNormalization d : ℝ) : ℂ)
          * boxCoeff Kern l * latticeChar l x := by
  have hnu : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hvol : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    exact_mod_cast hpos.ne'
  -- the kernel against the conjugate character: continuous, periodic
  have hHcont : Continuous fun w : X d => Kern w * latticeChar (-l) w :=
    hKcont.mul (continuous_latticeChar (-l))
  have hHper : PeriodicX2pi fun w : X d => Kern w * latticeChar (-l) w := by
    intro m w
    change Kern (w + twoPiShift m) * latticeChar (-l) (w + twoPiShift m)
      = Kern w * latticeChar (-l) w
    rw [hKper m w, periodicX2pi_latticeChar (-l) m w]
  -- the pointwise factorization `e^{il·y} = e^{il·x} e^{-il·(x-y)}`
  have hpt : ∀ y : X d, Kern (x - y) * latticeChar l y
      = latticeChar l x * (Kern (x - y) * latticeChar (-l) (x - y)) := by
    intro y
    have hsplit : latticeChar l x = latticeChar l (x - y) * latticeChar l y := by
      rw [← latticeChar_add_right]
      congr 1
      abel
    have hrearr : latticeChar l (x - y) * latticeChar l y
          * (Kern (x - y) * latticeChar (-l) (x - y))
        = latticeChar l (x - y) * latticeChar (-l) (x - y)
          * (Kern (x - y) * latticeChar l y) := by ring
    rw [hsplit, hrearr, latticeChar_mul_neg, one_mul]
  have hI : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
        Kern (x - y) * latticeChar l y)
      = latticeChar l x * ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-l) (x - y) := by
    have h1 : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar l y)
        = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            latticeChar l x * (Kern (x - y) * latticeChar (-l) (x - y)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [h1]
    exact integral_const_mul (latticeChar l x)
      (fun y : X d => Kern (x - y) * latticeChar (-l) (x - y))
  have hshift : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
        Kern (x - y) * latticeChar (-l) (x - y))
      = ∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-l) w :=
    setIntegral_sourceBox_sub_eq_of_periodic hHcont hHper x
  rw [torusConv_def, hI, hshift, setIntegral_mul_latticeChar_neg Kern l]
  ring

/-! ## The convolution theorem -/

/-- **The convolution theorem, blueprint item 19.13b**, in the `boxCoeff` normalization:

    boxCoeff (Kern ∗ u) k = (2π)^d · (2π)^{-d/2} · boxCoeff Kern k · boxCoeff u k .

The constant is **derived**, not chosen: in the mass-one coefficient `c_k` the statement is the
textbook `c_k(Kern ∗ u) = (2π)^d c_k(Kern) c_k(u)`, and `boxCoeff = ν_d⁻¹ c_k` turns that into the
displayed form.  It is cross-checked by `Limit.torusConv_latticeChar`, which produces the same
constant by a different route (a pointwise substitution rather than Fubini).

The proof is Fubini on `Q_d × Q_d` — legitimate because `Kern` is bounded, the box has finite
measure, and `u` is integrable on it — followed by the translation
`Limit.setIntegral_sourceBox_sub_shift_eq_of_periodic` applied to `w ↦ Kern w e^{-i⟪k,w⟫}`.

Regime: every `d`, every continuous `2π`-periodic kernel, every `u` integrable on the box, every
mode `k`. -/
theorem boxCoeff_torusConv {Kern u : X d → ℂ} (hKcont : Continuous Kern)
    (hKper : PeriodicX2pi Kern)
    (hu : IntegrableOn u (CylinderFourier.Internal.TorusBox.sourceBox d) volume)
    (k : LatticeVec d) :
    boxCoeff (torusConv Kern u) k
      = (((2 * Real.pi) ^ d : ℝ) : ℂ) * ((fourierModeNormalization d : ℝ) : ℂ)
          * boxCoeff Kern k * boxCoeff u k := by
  classical
  have hnu : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hvol : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    exact_mod_cast hpos.ne'
  have hvolQ := volume_sourceBox_ne_top d
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict
      (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hvolQ
  obtain ⟨C, hC0, hC⟩ := exists_norm_bound_of_continuous_periodic hKcont hKper
  -- the kernel against the conjugate character: continuous and periodic
  have hHcont : Continuous fun w : X d => Kern w * latticeChar (-k) w :=
    hKcont.mul (continuous_latticeChar (-k))
  have hHper : PeriodicX2pi fun w : X d => Kern w * latticeChar (-k) w := by
    intro m w
    change Kern (w + twoPiShift m) * latticeChar (-k) (w + twoPiShift m)
      = Kern w * latticeChar (-k) w
    rw [hKper m w, periodicX2pi_latticeChar (-k) m w]
  -- Fubini is legitimate: bounded kernel, finite box, integrable `u`
  have husnd : Integrable (fun p : X d × X d => u p.2)
      (((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d)).prod
        ((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d))) :=
    hu.comp_snd _
  have hprodint : Integrable (fun p : X d × X d =>
        Kern (p.1 - p.2) * latticeChar (-k) p.1 * u p.2)
      (((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d)).prod
        ((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d))) := by
    refine Integrable.mono' (husnd.norm.const_mul C) ?_ ?_
    · exact (((hKcont.comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_latticeChar (-k)).comp continuous_fst)).aestronglyMeasurable).mul
        husnd.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [norm_mul, norm_mul, norm_latticeChar, mul_one]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  -- the outer integral, expanded and swapped
  have hLHS : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        torusConv Kern u x * latticeChar (-k) x)
      = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            Kern (x - y) * latticeChar (-k) x * u y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change torusConv Kern u x * latticeChar (-k) x
      = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-k) x * u y
    have e1 : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, Kern (x - y) * u y)
          * latticeChar (-k) x
        = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            Kern (x - y) * u y * latticeChar (-k) x :=
      (integral_mul_const (latticeChar (-k) x) (fun y : X d => Kern (x - y) * u y)).symm
    rw [torusConv_def, e1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change Kern (x - y) * u y * latticeChar (-k) x = Kern (x - y) * latticeChar (-k) x * u y
    ring
  have hswap : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-k) x * u y)
      = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            Kern (x - y) * latticeChar (-k) x * u y :=
    integral_integral_swap hprodint
  -- the inner integral is the translation identity
  have hinner : ∀ y : X d, (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        Kern (x - y) * latticeChar (-k) x * u y)
      = ((∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
          * latticeChar (-k) y) * u y := by
    intro y
    have e2 : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-k) x * u y)
        = (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            Kern (x - y) * latticeChar (-k) x) * u y :=
      integral_mul_const (u y) (fun x : X d => Kern (x - y) * latticeChar (-k) x)
    have e4 : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-k) x)
        = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            Kern (x - y) * latticeChar (-k) (x - y) * latticeChar (-k) y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change Kern (x - y) * latticeChar (-k) x
        = Kern (x - y) * latticeChar (-k) (x - y) * latticeChar (-k) y
      have hsplit : latticeChar (-k) x = latticeChar (-k) (x - y) * latticeChar (-k) y := by
        rw [← latticeChar_add_right]
        congr 1
        abel
      rw [hsplit]
      ring
    have e5 : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-k) (x - y) * latticeChar (-k) y)
        = (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            Kern (x - y) * latticeChar (-k) (x - y)) * latticeChar (-k) y :=
      integral_mul_const (latticeChar (-k) y)
        (fun x : X d => Kern (x - y) * latticeChar (-k) (x - y))
    have e6 : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          Kern (x - y) * latticeChar (-k) (x - y))
        = ∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w :=
      setIntegral_sourceBox_sub_shift_eq_of_periodic hHcont hHper y
    rw [e2, e4, e5, e6]
  have houter : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
        ((∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
          * latticeChar (-k) y) * u y)
      = (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
          * ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, u y * latticeChar (-k) y := by
    have e7 : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          ((∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
            * latticeChar (-k) y) * u y)
        = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
              * (u y * latticeChar (-k) y) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change ((∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
            * latticeChar (-k) y) * u y
        = (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
            * (u y * latticeChar (-k) y)
      ring
    rw [e7]
    exact integral_const_mul
      (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
      (fun y : X d => u y * latticeChar (-k) y)
  have hmain : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        torusConv Kern u x * latticeChar (-k) x)
      = (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, Kern w * latticeChar (-k) w)
          * ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, u y * latticeChar (-k) y := by
    rw [hLHS, hswap, integral_congr_ae (Filter.Eventually.of_forall hinner), houter]
  -- assemble: divide the derived identity by the nonzero `ν_d (2π)^d`
  have hconv := setIntegral_mul_latticeChar_neg (torusConv Kern u) k
  rw [hmain, setIntegral_mul_latticeChar_neg Kern k,
    setIntegral_mul_latticeChar_neg u k] at hconv
  have hne : ((fourierModeNormalization d : ℝ) : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hnu hvol
  refine mul_left_cancel₀ hne ?_
  rw [← hconv]
  ring

/-! ## The physical-field bridge -/

/-- **Blueprint item 19.14 — the bridge that makes GATE U2-a's clause physical.**

The physical torus convolution `∇W ∗ (ρ − n₀)` of the source *is* this repository's
`Limit.physicalField`, provided the kernel's box coefficients are the field symbol:

    boxCoeff gradW k = −i k_j Ŵ(k) .

**The sign is derived here and nowhere else** (module docstring): the approved blueprint states
this hypothesis with `+i k_j Ŵ(k)`, and that is wrong against the landed
`Limit.bareFieldCoeff`, whose symbol is `−i k_j Ŵ(k)`.  Per the blueprint's own risk R4 the repair
goes into the hypothesis — the symbol a caller must supply — never into a compensating sign
downstream.  Read physically: `W k` is minus the box coefficient of the interaction kernel.

The proof does **not** invert the convolution.  It inverts `ρ − n₀` instead
(`Limit.hasSum_boxCoeff_fourierMode`, available because `ρ − n₀` is continuous, `2π`-periodic and
has absolutely summable coefficients by `hsum`), pushes the series through the box integral by
dominated convergence on a finite-measure set, evaluates each term by
`Limit.torusConv_latticeChar`, and resums.  The normalizations cancel **exactly**:
`ν_d² (2π)^d = 1`, since `ν_d = 1/√((2π)^d)`.

Regime: every `d`, every continuous `2π`-periodic `gradW` and `rho`, every `W`, `b`, `n0`, `t`,
`j`, `x`, under the stated symbol and coefficient identifications and `ℓ¹` trace. -/
theorem torusConv_gradW_eq_physicalField {W : LatticeVec d → ℂ} {gradW : X d → ℂ}
    {b : MixedCoeffField d d} {rho : X d → ℂ} {n0 : ℂ} {t : ℝ} {j : Fin d}
    (hKcont : Continuous gradW) (hKper : PeriodicX2pi gradW)
    (hgradW : ∀ k : LatticeVec d,
      boxCoeff gradW k = -(Complex.I * ((k j : ℝ) : ℂ) * W k))
    (hrhocont : Continuous rho) (hrhoper : PeriodicX2pi rho)
    (hrho : ∀ k : LatticeVec d, boxCoeff (fun y => rho y - n0) k = bareTrace b t k)
    (hsum : Summable fun k : LatticeVec d => ‖bareTrace b t k‖)
    (x : X d) :
    torusConv gradW (fun y => rho y - n0) x = physicalField W b t x j := by
  classical
  -- the exact cancellation `ν_d² (2π)^d = 1`
  have hnorm : ((fourierModeNormalization d : ℝ) : ℂ) ^ 2 * (((2 * Real.pi) ^ d : ℝ) : ℂ) = 1 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    have hr : (fourierModeNormalization d : ℝ) ^ 2 * ((2 * Real.pi) ^ d) = 1 := by
      rw [fourierModeNormalization, div_pow, one_pow, Real.sq_sqrt hpos.le]
      field_simp
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hr
  -- the shifted kernel is continuous and periodic
  have hshiftcont : Continuous fun y : X d => gradW (x - y) :=
    hKcont.comp (continuous_const.sub continuous_id)
  have hshiftper : PeriodicX2pi fun y : X d => gradW (x - y) := by
    intro m y
    change gradW (x - (y + twoPiShift m)) = gradW (x - y)
    have hneg : twoPiShift (-m) = -twoPiShift (d := d) m := by
      funext i
      simp only [twoPiShift, Pi.neg_apply, Int.cast_neg]
      ring
    have h1 : x - (y + twoPiShift m) = x - y + twoPiShift (-m) := by
      rw [hneg]
      abel
    rw [h1, hKper (-m) (x - y)]
  -- the mode is continuous and periodic
  have hfmcont : ∀ k : LatticeVec d, Continuous (fourierMode (d := d) k) := by
    intro k
    have hre : (fourierMode (d := d) k) = fun z : X d =>
        ((fourierModeNormalization d : ℝ) : ℂ) * latticeChar k z :=
      funext fun z => fourierMode_eq_latticeChar k z
    rw [hre]
    exact continuous_const.mul (continuous_latticeChar k)
  have hfmper : ∀ k : LatticeVec d, PeriodicX2pi (fourierMode (d := d) k) := by
    intro k m z
    rw [fourierMode_eq_latticeChar, fourierMode_eq_latticeChar, periodicX2pi_latticeChar k m z]
  have hfmnorm : ∀ (k : LatticeVec d) (z : X d),
      ‖fourierMode k z‖ = fourierModeNormalization d := by
    intro k z
    rw [fourierMode_eq_latticeChar, norm_mul, norm_latticeChar, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (fourierModeNormalization_nonneg d)]
  -- `ρ − n₀` expands in the box modes
  have hrcont : Continuous fun y : X d => rho y - n0 := hrhocont.sub continuous_const
  have hrper : PeriodicX2pi fun y : X d => rho y - n0 := by
    intro m y
    change rho (y + twoPiShift m) - n0 = rho y - n0
    rw [hrhoper m y]
  have hcoeffsum : Summable fun k : LatticeVec d => ‖boxCoeff (fun z => rho z - n0) k‖ := by
    refine hsum.congr fun k => ?_
    rw [hrho k]
  have hHS : ∀ y : X d, HasSum (fun k : LatticeVec d =>
      bareTrace b t k * fourierMode k y) (rho y - n0) := by
    intro y
    have h := hasSum_boxCoeff_fourierMode hrcont hrper hcoeffsum y
    have heq : (fun k : LatticeVec d => boxCoeff (fun z => rho z - n0) k * fourierMode k y)
        = fun k : LatticeVec d => bareTrace b t k * fourierMode k y := by
      funext k
      rw [hrho k]
    rwa [heq] at h
  -- integrability and summable dominating integrals
  obtain ⟨C, hC0, hC⟩ := exists_norm_bound_of_continuous_periodic hKcont hKper
  have hvolQ := volume_sourceBox_ne_top d
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict
      (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hvolQ
  have hFint : ∀ k : LatticeVec d,
      Integrable (fun y : X d => gradW (x - y) * (bareTrace b t k * fourierMode k y))
        ((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    intro k
    refine integrable_restrict_of_continuous_periodic
      (hshiftcont.mul (continuous_const.mul (hfmcont k))) ?_ hvolQ
    intro m y
    change gradW (x - (y + twoPiShift m)) * (bareTrace b t k * fourierMode k (y + twoPiShift m))
      = gradW (x - y) * (bareTrace b t k * fourierMode k y)
    have e1 : gradW (x - (y + twoPiShift m)) = gradW (x - y) := hshiftper m y
    have e2 : fourierMode k (y + twoPiShift m) = fourierMode k y := hfmper k m y
    rw [e1, e2]
  have hbound : ∀ (k : LatticeVec d) (y : X d),
      ‖gradW (x - y) * (bareTrace b t k * fourierMode k y)‖
        ≤ C * fourierModeNormalization d * ‖bareTrace b t k‖ := by
    intro k y
    rw [norm_mul, norm_mul, hfmnorm k y]
    have h1 : ‖gradW (x - y)‖ ≤ C := hC (x - y)
    have h2 : (0 : ℝ) ≤ ‖bareTrace b t k‖ := norm_nonneg _
    have h3 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg h2 h3)]
  have hFsum : Summable fun k : LatticeVec d =>
      ∫ y, ‖gradW (x - y) * (bareTrace b t k * fourierMode k y)‖
        ∂((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    set M : ℝ := ((volume : Measure (X d))
      (CylinderFourier.Internal.TorusBox.sourceBox d)).toReal * (C * fourierModeNormalization d)
      with hM
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun y => norm_nonneg _)
      (fun k => ?_) (hsum.mul_left M)
    have hle := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y : X d => norm_nonneg
        (gradW (x - y) * (bareTrace b t k * fourierMode k y)))
      (integrable_const (μ := (volume : Measure (X d)).restrict
          (CylinderFourier.Internal.TorusBox.sourceBox d))
        (C * fourierModeNormalization d * ‖bareTrace b t k‖))
      (Filter.Eventually.of_forall fun y : X d => hbound k y)
    refine hle.trans ?_
    have hreal : ((volume : Measure (X d)).restrict
        (CylinderFourier.Internal.TorusBox.sourceBox d)).real Set.univ
        = ((volume : Measure (X d))
            (CylinderFourier.Internal.TorusBox.sourceBox d)).toReal := by
      simp [MeasureTheory.Measure.real]
    have hval : ((volume : Measure (X d))
          (CylinderFourier.Internal.TorusBox.sourceBox d)).toReal
            * (C * fourierModeNormalization d * ‖bareTrace b t k‖)
        = M * ‖bareTrace b t k‖ := by
      rw [hM]; ring
    rw [integral_const, smul_eq_mul, hreal, hval]
  -- every term is the single-mode identity
  have hterm : ∀ k : LatticeVec d,
      (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          gradW (x - y) * (bareTrace b t k * fourierMode k y))
        = bareFieldCoeff W b t k j * latticeChar k x := by
    intro k
    have h1 : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          gradW (x - y) * (bareTrace b t k * fourierMode k y))
        = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            (((fourierModeNormalization d : ℝ) : ℂ) * bareTrace b t k)
              * (gradW (x - y) * latticeChar k y) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        change gradW (x - y) * (bareTrace b t k * fourierMode k y)
          = ((fourierModeNormalization d : ℝ) : ℂ) * bareTrace b t k
              * (gradW (x - y) * latticeChar k y)
        rw [fourierMode_eq_latticeChar]
        ring)
    have hcm : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          ((fourierModeNormalization d : ℝ) : ℂ) * bareTrace b t k
            * (gradW (x - y) * latticeChar k y))
        = ((fourierModeNormalization d : ℝ) : ℂ) * bareTrace b t k
            * ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
                gradW (x - y) * latticeChar k y :=
      integral_const_mul (((fourierModeNormalization d : ℝ) : ℂ) * bareTrace b t k)
        (fun y : X d => gradW (x - y) * latticeChar k y)
    have hconv : (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          gradW (x - y) * latticeChar k y)
        = torusConv gradW (fun y => latticeChar k y) x := rfl
    rw [h1, hcm, hconv, torusConv_latticeChar hKcont hKper k x, hgradW k]
    change ((fourierModeNormalization d : ℝ) : ℂ) * bareTrace b t k *
        ((((2 * Real.pi) ^ d : ℝ) : ℂ) * ((fourierModeNormalization d : ℝ) : ℂ)
          * -(Complex.I * ((k j : ℝ) : ℂ) * W k) * latticeChar k x)
      = -Complex.I * ((k j : ℤ) : ℂ) * W k * bareTrace b t k * latticeChar k x
    have hcast : (((k j : ℤ) : ℝ) : ℂ) = ((k j : ℤ) : ℂ) := by push_cast; ring
    rw [hcast]
    linear_combination (bareTrace b t k * (-(Complex.I * ((k j : ℤ) : ℂ) * W k))
      * latticeChar k x) * hnorm
  calc torusConv gradW (fun y => rho y - n0) x
      = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          ∑' k : LatticeVec d, gradW (x - y) * (bareTrace b t k * fourierMode k y) := by
        rw [torusConv_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
          (((hHS y).mul_left (gradW (x - y))).tsum_eq).symm)
    _ = ∑' k : LatticeVec d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          gradW (x - y) * (bareTrace b t k * fourierMode k y) :=
        (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∑' k : LatticeVec d, bareFieldCoeff W b t k j * latticeChar k x := tsum_congr hterm
    _ = physicalField W b t x j := rfl

/-! ## GATE U2-c's fidelity anchor: the defined field IS the convolution -/

/-- **`Limit.physFieldOfDensity` is the genuine torus convolution `∇W ∗ (ρ − n₀)`, whenever the
kernel is regular enough for that convolution to exist at all.**

This is the fidelity anchor for GATE U2-c.  The public uniqueness clause spells the competitor's
field as `physFieldOfDensity`, i.e. as the lattice synthesis of `−i k_j Ŵ(k)·ρ̂(k)`, because under
`cleanLD.tex`'s only hypothesis on the kernel (`|Ŵ(k)| ≤ C_w|k|^{-2}`) the function `∇W` is a
genuine distribution and a real-space convolution against it is undefined.  The present theorem
says the two spellings agree on the subclass of kernels where both make sense — so the definition
is not a reinterpretation of the source's `E_f = ∇W ∗ (ρ − n₀)`, it is that object.

**The symbol dictionary, derived and not transcribed.**  With `c_k(f) = Limit.massOneCoeff f k`
the textbook coefficient and `c_k(K ∗ u) = (2π)^d c_k(K) c_k(u)` the convolution theorem on the
`2π`-torus (`Limit.boxCoeff_torusConv`), matching the two displays forces

    (2π)^d · c_k(∂_j W_kernel) = −i k_j · W k ,     i.e.   W k = −(2π)^d · Ŵ(k)

for `Ŵ(k) = c_k(W_kernel)`, since `c_k(∂_j W_kernel) = i k_j Ŵ(k)`.  That is `hgradW` below.  The
repository's abstract symbol `W` is therefore `−(2π)^d` times the source's kernel coefficient, a
fixed nonzero real multiple; the substitution is a bijection of the source's hypothesis class
(`|Ŵ(k)| ≤ C_w|k|^{-2}` becomes `‖W k‖ ≤ ((2π)^d C_w)|k|^{-2}`, and average-zero and reality are
preserved), so **no class of kernels is excluded** by stating the public theorem at `W`.

Regime: every `d`, every continuous `2π`-periodic `gradW` and `rho`, every `W`, `n0`, `j`, `x`,
under the symbol identification and an `ℓ¹` density spectrum. -/
theorem torusConv_gradW_eq_physFieldOfDensity {W : LatticeVec d → ℂ} {gradW : X d → ℂ}
    {rho : X d → ℂ} {n0 : ℂ} {j : Fin d}
    (hKcont : Continuous gradW) (hKper : PeriodicX2pi gradW)
    (hgradW : ∀ k : LatticeVec d,
      (((2 * Real.pi) ^ d : ℝ) : ℂ) * massOneCoeff gradW k
        = -(Complex.I * ((k j : ℝ) : ℂ) * W k))
    (hrhocont : Continuous rho) (hrhoper : PeriodicX2pi rho)
    (hsum : Summable fun k : LatticeVec d => ‖boxCoeff (fun y => rho y - n0) k‖)
    (x : X d) :
    torusConv gradW (fun y => rho y - n0) x
      = physFieldOfDensity W (fun y => rho y - n0) x j := by
  classical
  have hnu : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hvol : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    exact_mod_cast hpos.ne'
  have hnorm : ((fourierModeNormalization d : ℝ) : ℂ) ^ 2 * (((2 * Real.pi) ^ d : ℝ) : ℂ) = 1 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    have hr : (fourierModeNormalization d : ℝ) ^ 2 * ((2 * Real.pi) ^ d) = 1 := by
      rw [fourierModeNormalization, div_pow, one_pow, Real.sq_sqrt hpos.le]
      field_simp
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hr
  -- the coefficient field carrying the density's own box coefficients, at `t = 0`
  set b : MixedCoeffField d d :=
    fun k _ => boxCoeff (fun y => rho y - n0) k with hb
  have hbare : ∀ k : LatticeVec d, bareTrace b (0 : ℝ) k = boxCoeff (fun y => rho y - n0) k :=
    fun _ => rfl
  -- the rescaled symbol the landed bridge asks for
  have hgradW' : ∀ k : LatticeVec d,
      boxCoeff gradW k
        = -(Complex.I * ((k j : ℝ) : ℂ) * (((fourierModeNormalization d : ℝ) : ℂ) * W k)) := by
    intro k
    have h := hgradW k
    rw [massOneCoeff_eq_nu_mul_boxCoeff] at h
    have hcancel : boxCoeff gradW k
        = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
            * -(Complex.I * ((k j : ℝ) : ℂ) * W k) := by
      field_simp at h ⊢
      linear_combination h
    rw [hcancel]
    have hinv : ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
        = ((fourierModeNormalization d : ℝ) : ℂ) := by
      field_simp
      linear_combination -hnorm
    rw [hinv]
    ring
  have hbridge := torusConv_gradW_eq_physicalField (W := fun k => ((fourierModeNormalization d :
      ℝ) : ℂ) * W k) (b := b) (t := (0 : ℝ)) (j := j) hKcont hKper hgradW' hrhocont hrhoper
    (fun k => (hbare k).symm) (by simpa only [hbare] using hsum) x
  rw [hbridge, physFieldOfDensity_def, physicalField]
  refine tsum_congr fun k => ?_
  rw [bareFieldCoeff, hbare k, massOneCoeff_eq_nu_mul_boxCoeff]
  push_cast
  ring

end

end Limit

end LandauDamping
