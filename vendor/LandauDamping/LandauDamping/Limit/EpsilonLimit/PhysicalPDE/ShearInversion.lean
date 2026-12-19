import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsClass
import LandauDamping.Limit.EpsilonLimit.JointRegularity.SpaceDeriv
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Modulation

/-!
# R8 Stage 4 — the sheared convolution inverts to a pointwise product

`Limit.shearDot` is the Fourier representation of the *only* nonlinearity of the profile equation:

    (shearDot t E u)(k, η) = ∑_l ∑_j E(l)_j · u_j(k − l, η − t·l)

is the coefficient field of the pointwise product `Φ·u`, where `Φ(z,v) = ∑_l E(l) e^{i l·(z + t v)}`
is the free-transport pullback of the torus field with coefficients `E`
(`Limit.barePullbackField`).  This module proves exactly that, for the double Fourier inversion
`profileReconstruction` of R8 Stage 1:

    profileReconstruction (shearDot t E u) z v
      = ∑_j (∑_l E(l)_j e^{i l·(z + t·v)}) · profileReconstruction (u j) z v .

**This is what turns the coefficient-level equation into the physical-space PDE.**  Everything else
in that passage is the chain rule; this identity is the analysis.

## What it costs, and where

Two interchanges, each paid for by one summability estimate and nothing else:

* **`k` against `l`** (`latticeProfile_shearDot`).  `Summable.tsum_comm'` against the majorant
  `‖E(l)‖·C·e^{−(λ/2)⟨k−l⟩^s}`, which is a *product* family after the lattice shear
  `(l, k) ↦ (l, k − l)` — an `Equiv` of `ℤ^d × ℤ^d`, so `Summable.mul_of_nonneg` applies.  The
  velocity-frequency factor of `HasMixedGevreyDecay.norm_le_split` is simply discarded against `1`
  here; it is not needed until the second interchange.
* **`l` against the `η`-integral** (`profileReconstruction_tsum_shearComponent`).
  `MeasureTheory.integral_tsum_of_summable_integral_norm` — the *real* summability form, so no
  `ℝ≥0∞` bookkeeping is incurred — against `‖E(l)‖·latticeProfileConst·∫e^{−(λ/2)⟨η⟩^s}`, the
  `l`-independence of the last factor being translation invariance of Lebesgue measure.

Both hypotheses are exactly `Summable (fun l => ‖E l j‖)` and `HasMixedGevreyDecay (u j) C λ s`,
and both are discharged at the `ε`-limit in `PhysicalPDE/Equation.lean`.

## The `2π` bookkeeping, resolved

The character that appears in the answer is `latticeChar`, the **unnormalized** `e^{i l·x}`, and not
`PeriodicSynthesis.fourierMode = (2π)^{-d/2}e^{i l·x}`.  That is forced, not chosen: `shearDot` is a
plain convolution in the lattice variable, and a plain convolution is diagonalized by the
multiplicative character.  The consequence, pinned in `PhysicalPDE/Density.lean`, is that the
physical field of `cleanLD.tex`'s definition is `(2π)^{d/2}·Limit.bareField`, because `bareField`
synthesizes the unnormalized coefficients `bareFieldCoeff` against the normalized character.  Had
this been left implicit, every term of the PDE would have been off by one factor of `(2π)^{d/2}` —
the blueprint's risk 2, met and disposed of here.

## Interval and regime

Every `d`, every `t` (no sign or horizon condition — the shear enters only through the translation
`η ↦ η − t·l`, which no estimate here sees), every `(z, v)`.  The Gevrey order `s` is arbitrary
positive: the subadditivity of `mixedBracket^s`, which would need `s ≤ 1`, is **not** used, because
the splitting `norm_le_split` is applied at the already-shifted arguments.  The three scalar
hypotheses `0 < lam`, `0 < s`, `0 ≤ C` are carried explicitly rather than read off `hu 0`, so that
the statements are also true (vacuously) at `d = 0`, where `Fin d` is empty.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-! ## Finite additivity of the two legs -/

/-- The lattice series is additive over a finite family, given termwise summability. -/
theorem latticeProfile_finsetSum {ι : Type*} (s : Finset ι) {b : ι → MixedCoeffField d d}
    (z : X d) (eta : EuclideanSpace ℝ (Fin d))
    (hsum : ∀ i ∈ s, Summable (fun k : LatticeVec d => b i k eta * fourierMode k z)) :
    latticeProfile (fun k xi => ∑ i ∈ s, b i k xi) z eta
      = ∑ i ∈ s, latticeProfile (b i) z eta := by
  rw [latticeProfile_def]
  have hcongr : ∀ k : LatticeVec d, (∑ i ∈ s, b i k eta) * fourierMode k z
      = ∑ i ∈ s, b i k eta * fourierMode k z := fun k => Finset.sum_mul _ _ _
  rw [tsum_congr hcongr]
  exact Summable.tsum_finsetSum hsum

/-- **The double inversion is additive over a finite family**, given termwise summability of the
lattice series and integrability of the velocity integrand. -/
theorem profileReconstruction_finsetSum {ι : Type*} (s : Finset ι) {b : ι → MixedCoeffField d d}
    (z : X d) (v : EuclideanSpace ℝ (Fin d))
    (hsum : ∀ i ∈ s, ∀ eta : EuclideanSpace ℝ (Fin d),
      Summable (fun k : LatticeVec d => b i k eta * fourierMode k z))
    (hint : ∀ i ∈ s, Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile (b i) z eta * velocityMode eta v) volume) :
    profileReconstruction (fun k eta => ∑ i ∈ s, b i k eta) z v
      = ∑ i ∈ s, profileReconstruction (b i) z v := by
  rw [profileReconstruction_def, velocitySynthesis_def]
  have hcongr : (∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile (fun k xi => ∑ i ∈ s, b i k xi) z eta * velocityMode eta v)
      = ∫ eta : EuclideanSpace ℝ (Fin d),
          ∑ i ∈ s, latticeProfile (b i) z eta * velocityMode eta v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
    dsimp only
    rw [latticeProfile_finsetSum s z eta (fun i hi => hsum i hi eta), Finset.sum_mul]
  rw [hcongr, integral_finsetSum s hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [profileReconstruction_def, velocitySynthesis_def]

/-! ## The shifted field stays in range of the two legs -/

namespace HasMixedGevreyDecay

variable {b : MixedCoeffField d d} {C lam s : ℝ}

/-- The lattice series of a *shifted* coefficient field converges: the majorant is the unshifted
one, reindexed by the lattice translation `k ↦ k − l`. -/
theorem summable_latticeTerm_coeffShift (h : HasMixedGevreyDecay b C lam s) (t : ℝ)
    (l : LatticeVec d) (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : LatticeVec d => coeffShift t l b k eta * fourierMode k z) := by
  have hmaj : Summable (fun k : LatticeVec d => latticeTermBound C lam s d (k - l)) :=
    (Equiv.summable_iff (f := latticeTermBound C lam s d)
      (Equiv.subRight l)).2 h.summable_latticeTermBound
  refine Summable.of_norm_bounded hmaj fun k => ?_
  have h1 := h.norm_latticeTerm_le z (eta - t • latticeToEuclidean l) (k - l)
  rw [norm_mul, norm_fourierMode] at h1
  rw [coeffShift_apply, norm_mul, norm_fourierMode]
  exact h1

/-- The lattice profile of a shifted coefficient field is integrable in the velocity frequency:
it is the unshifted profile translated by `t·l` and modulated by a unimodular constant. -/
theorem integrable_latticeProfile_coeffShift (h : HasMixedGevreyDecay b C lam s) (t : ℝ)
    (l : LatticeVec d) (z : X d) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile (coeffShift t l b) z eta) volume := by
  have hbase : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile b z eta) volume := h.integrable_latticeProfile z
  have hshift := hbase.comp_sub_right (t • latticeToEuclidean l)
  have hfun : (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfile (coeffShift t l b) z eta)
      = fun eta : EuclideanSpace ℝ (Fin d) =>
          latticeChar l z * latticeProfile b z (eta - t • latticeToEuclidean l) := by
    funext eta
    rw [latticeProfile_coeffShift]
  rw [hfun]
  exact hshift.const_mul _

/-- The velocity integrand of a shifted coefficient field is integrable. -/
theorem integrable_profileIntegrand_coeffShift (h : HasMixedGevreyDecay b C lam s) (t : ℝ)
    (l : LatticeVec d) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile (coeffShift t l b) z eta * velocityMode eta v) volume := by
  have hbase : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile b z eta * velocityMode eta v) volume :=
    h.integrable_profileIntegrand (z, v)
  have hshift := hbase.comp_sub_right (t • latticeToEuclidean l)
  have hfun : (fun eta : EuclideanSpace ℝ (Fin d) =>
        latticeProfile (coeffShift t l b) z eta * velocityMode eta v)
      = fun eta : EuclideanSpace ℝ (Fin d) =>
          (latticeChar l z * velocityMode (t • latticeToEuclidean l) v) *
            (latticeProfile b z (eta - t • latticeToEuclidean l) *
              velocityMode (eta - t • latticeToEuclidean l) v) := by
    funext eta
    rw [latticeProfile_coeffShift,
      velocityMode_eq_sub_mul eta (t • latticeToEuclidean l) v]
    ring
  rw [hfun]
  exact hshift.const_mul _

/-- The `L¹` mass of a shifted velocity fibre obeys the unshifted bound: translation invariance of
Lebesgue measure makes it independent of the shear mode `l`. -/
theorem integral_norm_latticeProfile_coeffShift_le (h : HasMixedGevreyDecay b C lam s) (t : ℝ)
    (l : LatticeVec d) (z : X d) :
    (∫ eta : EuclideanSpace ℝ (Fin d), ‖latticeProfile (coeffShift t l b) z eta‖)
      ≤ latticeProfileConst C lam s d *
          ∫ eta : EuclideanSpace ℝ (Fin d), Real.exp (-(lam / 2 * jbr eta ^ s)) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hbase : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(lam / 2 * jbr eta ^ s))) volume :=
    integrable_exp_neg_mul_jbr_rpow (d := d) hlam2 h.s_pos
  have hmajint : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d *
        Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s))) volume :=
    (hbase.comp_sub_right (t • latticeToEuclidean l)).const_mul _
  have hle : ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖latticeProfile (coeffShift t l b) z eta‖
        ≤ latticeProfileConst C lam s d *
            Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s)) := by
    intro eta
    rw [latticeProfile_coeffShift, norm_mul, norm_latticeChar, one_mul]
    exact h.norm_latticeProfile_le z (eta - t • latticeToEuclidean l)
  calc
    _ ≤ ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfileConst C lam s d *
        Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s)) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun eta =>
        norm_nonneg (latticeProfile (coeffShift t l b) z eta))
        hmajint (Filter.Eventually.of_forall hle)
    _ = latticeProfileConst C lam s d * ∫ eta : EuclideanSpace ℝ (Fin d),
        Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s)) :=
      integral_const_mul (latticeProfileConst C lam s d)
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s)))
    _ = _ :=
      congrArg (fun x : ℝ => latticeProfileConst C lam s d * x)
        (integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (fun eta : EuclideanSpace ℝ (Fin d) => Real.exp (-(lam / 2 * jbr eta ^ s)))
          (t • latticeToEuclidean l))

end HasMixedGevreyDecay

/-! ## The shear decomposition -/

/-- **The `l`-th term of the sheared product**, as a coefficient field in its own right:
`(shearComponent t E u l)(k, η) = ∑_j E(l)_j · u_j(k − l, η − t·l)`.

`shearDot` is its `l`-series by definition (`shearDot_eq_tsum_shearComponent`, `rfl`), and each term
is a finite combination of shifted fields, hence inverted by the modulation law. -/
def shearComponent (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (u : Fin d → MixedCoeffField d d)
    (l : LatticeVec d) : MixedCoeffField d d :=
  fun k eta => ∑ j : Fin d, E l j * coeffShift t l (u j) k eta

theorem shearDot_eq_tsum_shearComponent (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    shearDot t E u k eta = ∑' l : LatticeVec d, shearComponent t E u l k eta := rfl

/-- The total field mass at a shear mode — the `ℓ¹` summand of every estimate below. -/
def shearFieldMass (E : LatticeVec d → Fin d → ℂ) (l : LatticeVec d) : ℝ :=
  ∑ j : Fin d, ‖E l j‖

theorem shearFieldMass_nonneg (E : LatticeVec d → Fin d → ℂ) (l : LatticeVec d) :
    0 ≤ shearFieldMass E l :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem summable_shearFieldMass {E : LatticeVec d → Fin d → ℂ}
    (hE : ∀ j : Fin d, Summable (fun l : LatticeVec d => ‖E l j‖)) :
    Summable (shearFieldMass E) :=
  summable_sum fun j _ => hE j

/-! ## Each component inverts by the modulation law -/

variable {E : LatticeVec d → Fin d → ℂ} {u : Fin d → MixedCoeffField d d} {C lam s : ℝ}

/-- Termwise summability of a scalar multiple of a shifted lattice series. -/
theorem summable_shearTerm_component (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (t : ℝ) (l : LatticeVec d) (z : X d) (eta : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Summable (fun k : LatticeVec d =>
      (fun k' xi => E l j * coeffShift t l (u j) k' xi) k eta * fourierMode k z) := by
  have hbase := ((hu j).summable_latticeTerm_coeffShift t l z eta).mul_left (E l j)
  refine hbase.congr fun k => ?_
  ring

/-- The lattice series of a shear component, opened into its `j`-sum. -/
theorem latticeProfile_shearComponent (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (t : ℝ) (l : LatticeVec d) (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile (shearComponent t E u l) z eta
      = ∑ j : Fin d, E l j * (latticeChar l z * latticeProfile (u j) z
          (eta - t • latticeToEuclidean l)) := by
  have hstep : latticeProfile (shearComponent t E u l) z eta
      = ∑ j : Fin d, latticeProfile (fun k xi => E l j * coeffShift t l (u j) k xi) z eta :=
    latticeProfile_finsetSum Finset.univ z eta
      (fun j _ => summable_shearTerm_component hu t l z eta j)
  rw [hstep]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latticeProfile_const_mul, latticeProfile_coeffShift]

/-- **Each shear component inverts to a modulated finite combination.**  This is the modulation law
`profileReconstruction_coeffShift` read through the finite `j`-sum. -/
theorem profileReconstruction_shearComponent
    (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (t : ℝ) (l : LatticeVec d) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (shearComponent t E u l) z v
      = latticeChar l (z + t • euclideanToX v) *
          ∑ j : Fin d, E l j * profileReconstruction (u j) z v := by
  have hstep : profileReconstruction (shearComponent t E u l) z v
      = ∑ j : Fin d,
          profileReconstruction (fun k xi => E l j * coeffShift t l (u j) k xi) z v := by
    refine profileReconstruction_finsetSum Finset.univ z v
      (fun j _ eta => summable_shearTerm_component hu t l z eta j) (fun j _ => ?_)
    have hbase := (hu j).integrable_profileIntegrand_coeffShift t l z v
    have hfun : (fun eta : EuclideanSpace ℝ (Fin d) =>
          latticeProfile (fun k xi => E l j * coeffShift t l (u j) k xi) z eta
            * velocityMode eta v)
        = fun eta : EuclideanSpace ℝ (Fin d) => E l j *
            (latticeProfile (coeffShift t l (u j)) z eta * velocityMode eta v) := by
      funext eta
      rw [latticeProfile_const_mul]
      ring
    rw [hfun]
    exact hbase.const_mul _
  rw [hstep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [profileReconstruction_const_mul, profileReconstruction_coeffShift]
  ring

/-! ## Interchange 1 — the lattice mode against the shear mode -/

/-- The `(l, k)`-majorant of the shear series: summable because the lattice shear
`(l, k) ↦ (l, k − l)` turns it into a product family. -/
theorem summable_shearProdMajorant {A : LatticeVec d → ℝ} (hA : Summable A)
    (hA0 : ∀ l, 0 ≤ A l) {c lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    Summable (fun p : LatticeVec d × LatticeVec d =>
      c * (A p.1 * Real.exp (-(lam / 2 * latticeBracket (p.2 - p.1) ^ s)))) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  have hB : Summable (fun m : LatticeVec d => Real.exp (-(lam / 2 * latticeBracket m ^ s))) :=
    summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 hs
  have hprod : Summable (fun p : LatticeVec d × LatticeVec d =>
      A p.1 * Real.exp (-(lam / 2 * latticeBracket p.2 ^ s))) :=
    hA.mul_of_nonneg hB (Pi.le_def.2 fun l => hA0 l)
      (Pi.le_def.2 fun m => (Real.exp_pos _).le)
  let e : LatticeVec d × LatticeVec d ≃ LatticeVec d × LatticeVec d :=
    { toFun := fun p => (p.1, p.2 + p.1)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hcomp : Summable ((fun p : LatticeVec d × LatticeVec d =>
      A p.1 * Real.exp (-(lam / 2 * latticeBracket (p.2 - p.1) ^ s))) ∘ e) := by
    refine hprod.congr fun p => ?_
    show A p.1 * Real.exp (-(lam / 2 * latticeBracket p.2 ^ s))
        = A p.1 * Real.exp (-(lam / 2 * latticeBracket (p.2 + p.1 - p.1) ^ s))
    rw [add_sub_cancel_right]
  exact ((Equiv.summable_iff e).1 hcomp).mul_left c

/-- The termwise bound of the shear series, uniform in the position and the velocity frequency. -/
theorem norm_shearComponent_term_le (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (hlam : 0 < lam) (hC : 0 ≤ C)
    (t : ℝ) (z : X d) (eta : EuclideanSpace ℝ (Fin d)) (l k : LatticeVec d) :
    ‖shearComponent t E u l k eta * fourierMode k z‖
      ≤ fourierModeNormalization d * C *
          (shearFieldMass E l * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s))) := by
  classical
  have hterm : ∀ j : Fin d, ‖E l j * coeffShift t l (u j) k eta‖
      ≤ ‖E l j‖ * (C * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s))) := by
    intro j
    have hsplit := (hu j).norm_le_split (k - l) (eta - t • latticeToEuclidean l)
    have hle1 : Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hjbr : (0 : ℝ) < jbr (eta - t • latticeToEuclidean l) ^ s :=
        Real.rpow_pos_of_pos (jbr_pos _) s
      nlinarith
    have hstep : ‖coeffShift t l (u j) k eta‖
        ≤ C * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) := by
      refine hsplit.trans ?_
      have hmul : Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) *
            Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s))
          ≤ Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) * 1 :=
        mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      calc C * (Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) *
            Real.exp (-(lam / 2 * jbr (eta - t • latticeToEuclidean l) ^ s)))
          ≤ C * (Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) * 1) :=
            mul_le_mul_of_nonneg_left hmul hC
        _ = C * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) := by ring
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
  have hsum : ‖shearComponent t E u l k eta‖
      ≤ shearFieldMass E l * (C * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s))) := by
    refine (norm_sum_le _ _).trans ?_
    rw [shearFieldMass, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hterm j
  rw [norm_mul, norm_fourierMode]
  calc ‖shearComponent t E u l k eta‖ * fourierModeNormalization d
      ≤ (shearFieldMass E l * (C * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)))) *
          fourierModeNormalization d :=
        mul_le_mul_of_nonneg_right hsum (fourierModeNormalization_nonneg d)
    _ = fourierModeNormalization d * C *
          (shearFieldMass E l * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s))) := by ring

/-- **Interchange 1.**  The lattice series of the sheared product is the shear series of the
lattice series. -/
theorem latticeProfile_shearDot (hE : ∀ j : Fin d, Summable (fun l : LatticeVec d => ‖E l j‖))
    (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (hlam : 0 < lam) (hs : 0 < s) (hC : 0 ≤ C)
    (t : ℝ) (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile (shearDot t E u) z eta
      = ∑' l : LatticeVec d, latticeProfile (shearComponent t E u l) z eta := by
  classical
  have hA : Summable (shearFieldMass E) := summable_shearFieldMass hE
  have hmaj := summable_shearProdMajorant (A := shearFieldMass E) hA
    (shearFieldMass_nonneg E) (c := fourierModeNormalization d * C) hlam hs
  have hunc : Summable (Function.uncurry (fun (l k : LatticeVec d) =>
      shearComponent t E u l k eta * fourierMode k z)) := by
    refine Summable.of_norm_bounded hmaj fun p => ?_
    exact norm_shearComponent_term_le hu hlam hC t z eta p.1 p.2
  have hl : ∀ l : LatticeVec d, Summable (fun k : LatticeVec d =>
      shearComponent t E u l k eta * fourierMode k z) := fun l => hunc.prod_factor l
  have hCn : (0 : ℝ) ≤ fourierModeNormalization d * C :=
    mul_nonneg (fourierModeNormalization_nonneg d) hC
  have hk : ∀ k : LatticeVec d, Summable (fun l : LatticeVec d =>
      shearComponent t E u l k eta * fourierMode k z) := by
    intro k
    refine Summable.of_norm_bounded
      (g := fun l : LatticeVec d => fourierModeNormalization d * C * shearFieldMass E l)
      (hA.mul_left _) fun l => ?_
    refine (norm_shearComponent_term_le hu hlam hC t z eta l k).trans ?_
    have hexp : Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : (0 : ℝ) < latticeBracket (k - l) ^ s :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_latticeBracket _)) s
      nlinarith
    have hmass : (0 : ℝ) ≤ shearFieldMass E l := shearFieldMass_nonneg E l
    calc fourierModeNormalization d * C *
          (shearFieldMass E l * Real.exp (-(lam / 2 * latticeBracket (k - l) ^ s)))
        ≤ fourierModeNormalization d * C * (shearFieldMass E l * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hmass) hCn
      _ = fourierModeNormalization d * C * shearFieldMass E l := by ring
  have hopen : latticeProfile (shearDot t E u) z eta
      = ∑' k : LatticeVec d, ∑' l : LatticeVec d,
          shearComponent t E u l k eta * fourierMode k z := by
    rw [latticeProfile_def]
    refine tsum_congr fun k => ?_
    rw [shearDot_eq_tsum_shearComponent, ← tsum_mul_right]
  rw [hopen, Summable.tsum_comm' hunc hl hk]
  exact tsum_congr fun l => rfl

/-! ## Interchange 2 — the shear mode against the velocity integral -/

/-- **Interchange 2.**  The double inversion of the sheared product is the shear series of the
inversions. -/
theorem profileReconstruction_tsum_shearComponent
    (hE : ∀ j : Fin d, Summable (fun l : LatticeVec d => ‖E l j‖))
    (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (hlam : 0 < lam) (hs : 0 < s) (hC : 0 ≤ C)
    (t : ℝ) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (shearDot t E u) z v
      = ∑' l : LatticeVec d, profileReconstruction (shearComponent t E u l) z v := by
  classical
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  have hA : Summable (shearFieldMass E) := summable_shearFieldMass hE
  -- each fibre is integrable
  have hFint : ∀ l : LatticeVec d, Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile (shearComponent t E u l) z eta * velocityMode eta v) volume := by
    intro l
    have hfun : (fun eta : EuclideanSpace ℝ (Fin d) =>
          latticeProfile (shearComponent t E u l) z eta * velocityMode eta v)
        = fun eta : EuclideanSpace ℝ (Fin d) =>
            ∑ j : Fin d, E l j *
              (latticeProfile (coeffShift t l (u j)) z eta * velocityMode eta v) := by
      funext eta
      rw [latticeProfile_shearComponent hu t l z eta, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [latticeProfile_coeffShift]
      ring
    rw [hfun]
    exact integrable_finsetSum Finset.univ fun j _ =>
      ((hu j).integrable_profileIntegrand_coeffShift t l z v).const_mul _
  -- the `L¹` masses are dominated by a summable family
  have hmass : ∀ l : LatticeVec d,
      (∫ eta : EuclideanSpace ℝ (Fin d),
          ‖latticeProfile (shearComponent t E u l) z eta * velocityMode eta v‖)
        ≤ shearFieldMass E l * (latticeProfileConst C lam s d *
            ∫ eta : EuclideanSpace ℝ (Fin d), Real.exp (-(lam / 2 * jbr eta ^ s))) := by
    intro l
    have hintmaj : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
        ∑ j : Fin d, ‖E l j‖ * ‖latticeProfile (coeffShift t l (u j)) z eta‖) volume :=
      integrable_finsetSum Finset.univ fun j _ =>
        (((hu j).integrable_latticeProfile_coeffShift t l z).norm).const_mul _
    have hnorm : ∀ eta : EuclideanSpace ℝ (Fin d),
        ‖latticeProfile (shearComponent t E u l) z eta * velocityMode eta v‖
          ≤ ∑ j : Fin d, ‖E l j‖ * ‖latticeProfile (coeffShift t l (u j)) z eta‖ := by
      intro eta
      rw [norm_mul, norm_velocityMode, mul_one, latticeProfile_shearComponent hu t l z eta]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [latticeProfile_coeffShift]
      exact le_of_eq (norm_mul _ _)
    have hmono := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun eta => norm_nonneg
        (latticeProfile (shearComponent t E u l) z eta * velocityMode eta v))
      hintmaj (Filter.Eventually.of_forall hnorm)
    refine hmono.trans ?_
    rw [integral_finsetSum Finset.univ (fun j _ =>
      (((hu j).integrable_latticeProfile_coeffShift t l z).norm).const_mul _)]
    rw [shearFieldMass, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpull : (∫ eta : EuclideanSpace ℝ (Fin d),
          ‖E l j‖ * ‖latticeProfile (coeffShift t l (u j)) z eta‖)
        = ‖E l j‖ * ∫ eta : EuclideanSpace ℝ (Fin d),
            ‖latticeProfile (coeffShift t l (u j)) z eta‖ := integral_const_mul _ _
    rw [hpull]
    exact mul_le_mul_of_nonneg_left
      ((hu j).integral_norm_latticeProfile_coeffShift_le t l z) (norm_nonneg _)
  have hsummass : Summable (fun l : LatticeVec d =>
      ∫ eta : EuclideanSpace ℝ (Fin d),
        ‖latticeProfile (shearComponent t E u l) z eta * velocityMode eta v‖) :=
    Summable.of_nonneg_of_le (fun l => integral_nonneg fun eta => norm_nonneg _) hmass
      (hA.mul_right _)
  have hswap := integral_tsum_of_summable_integral_norm
    (F := fun (l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) =>
      latticeProfile (shearComponent t E u l) z eta * velocityMode eta v) hFint hsummass
  have hpt : ∀ eta : EuclideanSpace ℝ (Fin d),
      (∑' l : LatticeVec d,
          latticeProfile (shearComponent t E u l) z eta * velocityMode eta v)
        = latticeProfile (shearDot t E u) z eta * velocityMode eta v := by
    intro eta
    rw [tsum_mul_right, ← latticeProfile_shearDot hE hu hlam hs hC t z eta]
  rw [profileReconstruction_def, velocitySynthesis_def]
  have hgoal : (∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile (shearDot t E u) z eta * velocityMode eta v)
      = ∑' l : LatticeVec d, ∫ eta : EuclideanSpace ℝ (Fin d),
          latticeProfile (shearComponent t E u l) z eta * velocityMode eta v := by
    rw [hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun eta => (hpt eta).symm)
  rw [hgoal, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [profileReconstruction_def, velocitySynthesis_def]

/-! ## The theorem -/

/-- **The sheared convolution inverts to a pointwise product.**

    profileReconstruction (shearDot t E u) z v
      = ∑_j (∑_l E(l)_j·e^{i l·(z + t·v)}) · profileReconstruction (u j) z v .

The bracket on the right is the free-transport pullback of the torus field with coefficients `E`,
evaluated at the characteristic point `z + t·v` — `Limit.barePullbackField` up to the
`(2π)^{d/2}` normalization pinned in `PhysicalPDE/Density.lean`.

Interval and regime: every `t`, `z`, `v`; the hypotheses are `ℓ¹` summability of the field
coefficients and joint Gevrey decay of the multiplicand, both discharged unconditionally at the
`ε`-limit. -/
theorem profileReconstruction_shearDot
    (hE : ∀ j : Fin d, Summable (fun l : LatticeVec d => ‖E l j‖))
    (hu : ∀ j : Fin d, HasMixedGevreyDecay (u j) C lam s)
    (hlam : 0 < lam) (hs : 0 < s) (hC : 0 ≤ C)
    (t : ℝ) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (shearDot t E u) z v
      = ∑ j : Fin d,
          (∑' l : LatticeVec d, E l j * latticeChar l (z + t • euclideanToX v)) *
            profileReconstruction (u j) z v := by
  classical
  have hsummable : ∀ j : Fin d, Summable (fun l : LatticeVec d =>
      E l j * latticeChar l (z + t • euclideanToX v) * profileReconstruction (u j) z v) := by
    intro j
    refine Summable.of_norm_bounded
      (g := fun l : LatticeVec d => ‖E l j‖ * ‖profileReconstruction (u j) z v‖)
      ((hE j).mul_right _) fun l => ?_
    rw [norm_mul, norm_mul, norm_latticeChar, mul_one]
  rw [profileReconstruction_tsum_shearComponent hE hu hlam hs hC t z v]
  have hterm : ∀ l : LatticeVec d,
      profileReconstruction (shearComponent t E u l) z v
        = ∑ j : Fin d,
            E l j * latticeChar l (z + t • euclideanToX v) * profileReconstruction (u j) z v := by
    intro l
    rw [profileReconstruction_shearComponent hu t l z v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun j _ => hsummable j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tsum_mul_right]

end

end Limit

end LandauDamping
